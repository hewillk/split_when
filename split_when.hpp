#include <functional>
#include <ranges>

namespace std::ranges {

template<view V, indirect_unary_predicate<iterator_t<V>> Pred>
  requires input_range<V>
struct split_by_view : view_interface<split_by_view<V, Pred>> {
  V base_ = V();
  __detail::__box<Pred> pred_;
  __detail::__non_propagating_cache<iterator_t<V>> current_;

  struct inner_iterator {
    split_by_view* parent_ = nullptr;
    constexpr explicit inner_iterator(split_by_view* parent) : parent_(parent) { }

    using iterator_concept = input_iterator_tag;
    using difference_type = range_difference_t<V>;
    using value_type = range_value_t<V>;

    inner_iterator(inner_iterator&&) = default;
    inner_iterator& operator=(inner_iterator&&) = default;

    constexpr const iterator_t<V>&
    base() const& {
      return *parent_->current_;
    }

    constexpr range_reference_t<V>
    operator*() const {
      return **parent_->current_;
    }

    constexpr inner_iterator&
    operator++() {
      ++*parent_->current_;
      return *this;
    }

    constexpr void
    operator++(int) {
      ++*this;
    }

    friend constexpr bool
    operator==(const inner_iterator& x, default_sentinel_t) {
      const auto& current = *x.parent_->current_;
      return current == ranges::end(x.parent_->base_) || invoke(*x.parent_->pred_, *current);
    }

    friend constexpr range_rvalue_reference_t<V>
    iter_move(const inner_iterator& i) noexcept(noexcept(ranges::iter_move(*i.parent_->current_))) {
      return ranges::iter_move(*i.parent_->current_);
    }

    friend constexpr void
    iter_swap(const inner_iterator& x,
              const inner_iterator& y) noexcept(noexcept(ranges::iter_swap(*x.parent_->current_,
                                                                           *y.parent_->current_)))
      requires indirectly_swappable<iterator_t<V>>
    {
      ranges::iter_swap(*x.parent_->current_, *y.parent_->current_);
    }
  };

  struct outer_iterator {
    split_by_view* parent_ = nullptr;
    bool has_segment_ = false;
    constexpr outer_iterator(split_by_view* parent, bool has_segment)
      : parent_(parent), has_segment_(has_segment) { }

    using iterator_concept = input_iterator_tag;
    using difference_type = range_difference_t<V>;

    struct value_type : view_interface<value_type> {
      split_by_view* parent_;  // exposition only
      constexpr explicit value_type(split_by_view* parent) : parent_(parent) { }

      constexpr inner_iterator
      begin() const noexcept {
        return inner_iterator{parent_};
      }

      constexpr default_sentinel_t
      end() const noexcept {
        return default_sentinel;
      }
    };

    outer_iterator(outer_iterator&&) = default;
    outer_iterator& operator=(outer_iterator&&) = default;

    constexpr value_type
    operator*() const {
      return value_type{parent_};
    }

    constexpr outer_iterator&
    operator++() {
      auto& current = *parent_->current_;
      const auto end = ranges::end(parent_->base_);
      // Find the next delimiter.
      current = ranges::find_if(std::move(current), end, std::ref(*parent_->pred_));
      // No delimiter was found: the segment we were on was the last one.
      if (current == end) {
        has_segment_ = false;
        return *this;
      }

      // Skip the entire delimiter run. A segment follows it: a non-empty one, or the
      // trailing empty one if the run reached the end of the source.
      current = ranges::find_if_not(std::move(current), end, std::ref(*parent_->pred_));
      has_segment_ = true;
      return *this;
    }

    constexpr void
    operator++(int) {
      ++*this;
    }

    friend constexpr bool
    operator==(const outer_iterator& x, default_sentinel_t) noexcept {
      return !x.has_segment_;
    }
  };

  split_by_view()
    requires default_initializable<V> && default_initializable<Pred>
  = default;

  constexpr explicit split_by_view(V base, Pred pred)
    : base_(std::move(base)), pred_(std::move(pred)) { }

  constexpr V
  base() const&
    requires copy_constructible<V>
  {
    return base_;
  }

  constexpr V
  base() && {
    return std::move(base_);
  }

  constexpr const Pred&
  pred() const {
    return *pred_;
  }

  constexpr auto
  begin() {
    current_ = ranges::begin(base_);
    // An empty source has no segments; otherwise the first segment exists (it may be empty).
    return outer_iterator{this, *current_ != ranges::end(base_)};
  }

  constexpr default_sentinel_t
  end() const noexcept {
    return default_sentinel;
  }
};

template<view V, indirect_unary_predicate<iterator_t<V>> Pred>
  requires forward_range<V>
struct split_by_view<V, Pred> : view_interface<split_by_view<V, Pred>> {
  V base_ = V();
  __detail::__box<Pred> pred_;
  __detail::__non_propagating_cache<subrange<iterator_t<V>>> cached_next_;

  constexpr subrange<iterator_t<V>>
  find_next(iterator_t<V> it) {
    const auto end = ranges::end(base_);
    auto b = ranges::find_if(it, end, std::ref(*pred_));
    if (b == end)
      return {b, b};
    auto e = ranges::find_if_not(b, end, std::ref(*pred_));
    return {b, e};
  }

  struct iterator {
    split_by_view* parent_ = nullptr;
    iterator_t<V> current_ = iterator_t<V>();
    subrange<iterator_t<V>> next_ = subrange<iterator_t<V>>();
    bool trailing_empty_ = false;

    constexpr iterator(split_by_view* parent, iterator_t<V> current, subrange<iterator_t<V>> next)
      : parent_(parent), current_(current), next_(next) { }

    using iterator_concept = forward_iterator_tag;
    using iterator_category = input_iterator_tag;
    using value_type = subrange<iterator_t<V>>;
    using difference_type = range_difference_t<V>;

    iterator() = default;

    constexpr iterator_t<V>
    base() const {
      return current_;
    }

    constexpr value_type
    operator*() const {
      return {current_, next_.begin()};
    }

    constexpr iterator&
    operator++() {
      current_ = next_.begin();
      const auto end = ranges::end(parent_->base_);
      if (current_ != end) {
        current_ = next_.end();
        if (current_ == end) {
          // The input ends with a delimiter run: one more (empty) piece.
          trailing_empty_ = true;
          next_ = {current_, current_};
        } else
          next_ = parent_->find_next(current_);
      } else
        trailing_empty_ = false;
      return *this;
    }

    constexpr iterator
    operator++(int) {
      auto tmp = *this;
      ++*this;
      return tmp;
    }

    friend constexpr bool
    operator==(const iterator& x, const iterator& y) {
      return x.current_ == y.current_ && x.trailing_empty_ == y.trailing_empty_;
    }
  };

  struct sentinel {
    sentinel_t<V> end_ = sentinel_t<V>();
    constexpr explicit sentinel(sentinel_t<V> end) : end_(end) { }

    sentinel() = default;

    friend constexpr bool
    operator==(const iterator& x, const sentinel& y) {
      return x.current_ == y.end_ && !x.trailing_empty_;
    }
  };

 public:
  split_by_view()
    requires std::default_initializable<V> && std::default_initializable<Pred>
  = default;

  constexpr explicit split_by_view(V base, Pred pred)
    : base_(std::move(base)), pred_(std::move(pred)) { }

  constexpr V
  base() const&
    requires std::copy_constructible<V>
  {
    return base_;
  }

  constexpr V
  base() && {
    return std::move(base_);
  }

  constexpr const Pred&
  pred() const {
    return *pred_;
  }

  constexpr iterator
  begin() {
    if (!cached_next_)
      cached_next_ = find_next(ranges::begin(base_));
    return {this, ranges::begin(base_), *cached_next_};
  }

  constexpr auto
  end() {
    if constexpr (common_range<V>)
      return iterator(this, ranges::end(base_), {});
    else
      return sentinel(ranges::end(base_));
  }
};

template<class R, class Pred>
split_by_view(R&&, Pred) -> split_by_view<views::all_t<R>, Pred>;

namespace views {

struct SplitBy : __adaptor::_RangeAdaptor<SplitBy> {
  template<viewable_range R, class Pred>
    requires requires { split_by_view(std::declval<R>(), std::declval<Pred>()); }
  constexpr auto
  operator()(R&& r, Pred&& pred) const {
    return split_by_view(std::forward<R>(r), std::forward<Pred>(pred));
  }

  using _RangeAdaptor<SplitBy>::operator();
  static constexpr int _S_arity = 2;
  static constexpr bool _S_has_simple_extra_args = true;
};

inline constexpr SplitBy split_by;
}  // namespace views

}  // namespace std::ranges
