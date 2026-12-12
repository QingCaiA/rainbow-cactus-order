import Rainbow.Roots
import Rainbow.Twins
import Rainbow.FreeBridge
import Rainbow.Grove

open Finset
namespace Rainbow
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T : Finset V} {B : Finset C} {c : V → V → C} {b A h : ℕ}

noncomputable def linkRate (h : ℕ) := freeRate h + h + twinRate h

def ReadyHost (c : V → V → C) (S : Finset V) (B : Finset C) (b h : ℕ) : Prop :=
  (5*h*h+2)*b < (abundant c S (h+1)).card ∨
  ∃ T ⊆ abundant c S (h+1), h+1 < T.card ∧
    ∀ v ∈ T, linkRate (h+1)*b < (nbr c S B v).card

lemma ready_host (H : Caps c S B b A) (hh : 3 ≤ h) (ha : b ≤ A)
    (ns : S.card^2 ≤ b^3) (big : Excess c S B (h+1) (linkRate (h+1)) b A) :
    ReadyHost c S B b h := by
  rcases root_choice H (by omega) ha ns big with many|many
  · exact .inl (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by nlinarith)) many)
  exact .inr ⟨_,filter_subset _ _,many,fun _ a => (mem_filter.mp a).2⟩

end Rainbow
