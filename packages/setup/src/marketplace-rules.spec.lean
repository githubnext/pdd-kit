import «marketplace-rules.types»

namespace MarketplaceRules

theorem getElem!_append_lt (xs : Array Int) (x : Int) (k : Nat) (hk : k < xs.size) :
    (xs ++ #[x])[k]! = xs[k]! := by
  rw [getElem!_pos (xs ++ #[x]) k (by simp; omega), getElem!_pos xs k hk, Array.getElem_append_left hk]

theorem getElem!_append_size (xs : Array Int) (x : Int) :
    (xs ++ #[x])[xs.size]! = x := by
  rw [getElem!_pos (xs ++ #[x]) xs.size (by simp), Array.getElem_append_right (by omega)]
  simp

end MarketplaceRules
