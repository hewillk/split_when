#include <ranges>

namespace std::ranges {

template<view V, indirect_unary_predicate<iterator_t<V>> Pred>
  requires input_range<V>
struct split_when_view : view_interface<split_when_view<V, Pred>> {
  V base_ = V();
  __detail::__box<Pred> pred_;
  __detail::__non_propagating_cache<iterator_t<V>> current_;

  struct inner_iterator {
    split_when_view* parent_ = nullptr;
    constexpr explicit inner_iterator(split_when_view* parent) : parent_(parent) { }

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
    split_when_view* parent_ = nullptr;
    bool trailing_empty_ = false;
    constexpr explicit outer_iterator(split_when_view* parent) : parent_(parent) { }

    using iterator_concept = input_iterator_tag;
    using difference_type = range_difference_t<V>;

    struct value_type : view_interface<value_type> {
      split_when_view* parent_;  // exposition only
      constexpr explicit value_type(split_when_view* parent) : parent_(parent) { }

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
      if (trailing_empty_) {
        trailing_empty_ = false;
        return *this;
      }

      auto& current = *parent_->current_;
      const auto end = ranges::end(parent_->base_);

      // Find the next delimiter.
      while (current != end && !invoke(*parent_->pred_, *current))
        ++current;
      // No delimiter was found.
      if (current == end)
        return *this;
      // Skip the entire delimiter run.
      do
        ++current;
      while (current != end && invoke(*parent_->pred_, *current));

      // Preserve a trailing empty subrange.
      if (current == end)
        trailing_empty_ = true;

      return *this;
    }

    constexpr void
    operator++(int) {
      ++*this;
    }

    friend constexpr bool
    operator==(const outer_iterator& x, default_sentinel_t) {
      return *x.parent_->current_ == ranges::end(x.parent_->base_) && !x.trailing_empty_;
    }
  };

  split_when_view()
    requires default_initializable<V> && default_initializable<Pred>
  = default;

  constexpr explicit split_when_view(V base, Pred pred)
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
    return outer_iterator{this};
  }

  constexpr default_sentinel_t
  end() const noexcept {
    return default_sentinel;
  }
};

template<view V, indirect_unary_predicate<iterator_t<V>> Pred>
  requires forward_range<V>
struct split_when_view<V, Pred> : view_interface<split_when_view<V, Pred>> {
  V base_ = V();
  __detail::__box<Pred> pred_;

  constexpr subrange<iterator_t<V>>
  find_next(iterator_t<V> it) {
    auto b = ranges::find_if(it, ranges::end(base_), std::ref(*pred_));
    if (b == ranges::end(base_))
      return {b, b};
    auto e = ranges::find_if_not(b, ranges::end(base_), std::ref(*pred_));
    return {b, e};
  }

  struct iterator {
    split_when_view* parent_ = nullptr;
    iterator_t<V> current_ = iterator_t<V>();
    subrange<iterator_t<V>> next_ = subrange<iterator_t<V>>();
    bool trailing_empty_ = false;

    constexpr iterator(split_when_view& parent, iterator_t<V> current, subrange<iterator_t<V>> next)
      : parent_(std::addressof(parent)), current_(std::move(current)), next_(std::move(next)) { }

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
      if (current_ != ranges::end(parent_->base_)) {
        current_ = next_.end();
        if (current_ == ranges::end(parent_->base_)) {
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
    constexpr explicit sentinel(split_when_view& parent) : end_(ranges::end(parent.base_)) { }

    sentinel() = default;

    friend constexpr bool
    operator==(const iterator& x, const sentinel& y) {
      return x.current_ == y.end_ && !x.trailing_empty_;
    }
  };

 public:
  split_when_view()
    requires std::default_initializable<V> && std::default_initializable<Pred>
  = default;

  constexpr explicit split_when_view(V base, Pred pred)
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
    return iterator{*this, ranges::begin(base_), find_next(ranges::begin(base_))};
  }

  constexpr auto
  end() {
    if constexpr (common_range<V>)
      return iterator{*this, ranges::end(base_), {}};
    else
      return sentinel{*this};
  }
};

template<class R, class Pred>
split_when_view(R&&, Pred) -> split_when_view<views::all_t<R>, Pred>;

}  // namespace std::ranges
