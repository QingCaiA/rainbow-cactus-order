import Rainbow.Positive
import Rainbow.Seven
import Rainbow.Bundle
import Rainbow.ModuleSize
import Rainbow.SplitOne

/-!
# An obstruction and a separation within the three-cycle cacti

All quantities in the final separation are least eventual thresholds.
-/
open Finset Filter
namespace Rainbow

theorem twin_realization {k n : ℕ} (hk : 28 ≤ k) (hn : 100 * smallScale k ≤ n)
    (e : Fin k → ℕ) (he : (∑ i, e i) = n.choose 2) :
    ∃ c : Fin n → Fin n → Fin k, Matches e c ∧
      ∃ Y : Finset (Fin n), TwinPartition c Y := by
  obtain ⟨x,t,r,eq,hr,ht,hx,cap,small⟩ := module_sizes_of_ge hk hn
  obtain ⟨f,g,j,p,hg,pay⟩ := bundle_plan (by omega) hr ht hx cap small e (by rwa [← eq])
  exact module_realize (by omega) eq p hg pay

namespace Graph

/-- The same realization avoids every target failing the one-sided test. -/
theorem split_realization {k n : ℕ} (hk : 28 ≤ k) (hn : 100 * smallScale k ≤ n)
    (e : Fin k → ℕ) (he : (∑ i, e i) = n.choose 2) :
    ∃ c : Fin n → Fin n → Fin k, Matches e c ∧ ¬ Copy c univ Chain ∧
      ∀ (W : Type*) [DecidableEq W] (X : Finset W) (G : W → W → Prop),
        Copy c X G → SplitOne G X := by
  obtain ⟨c,mat,_,t⟩ := twin_realization hk hn e he
  exact ⟨c,mat,chain_free mat.1 t,fun _ _ _ _ => copy_split_one t⟩

private theorem least_upper {W : Type*} {X : Finset W} {G : W → W → Prop} {k : ℕ}
    (up : Universal X G k ⌈100 * smallScale k⌉₊) :
    ∃ N : ℕ, IsLeast {n | Universal X G k n} N ∧
      (N:ℝ) < 100 * smallScale k + 1 := by
  classical
  have ex : ∃ N : ℕ, Universal X G k N := ⟨_,up⟩
  refine ⟨Nat.find ex,Nat.isLeast_find ex,?_⟩
  have hn : (Nat.find ex : ℝ) ≤ ↑⌈100 * smallScale k⌉₊ := Nat.cast_le.mpr (Nat.find_min' ex up)
  exact hn.trans_lt (Nat.ceil_lt_add_one (by unfold smallScale;positivity))

theorem nonsplit_upper {W : Type*} [DecidableEq W] {X : Finset W} {G : W → W → Prop}
    (no : ¬ SplitOne G X) {k : ℕ} (hk : 28 ≤ k) :
    ∃ N : ℕ, IsLeast {n | Universal X G k n} N ∧
      (N:ℝ) < 100 * smallScale k + 1 := by
  apply least_upper
  intro n hn e he
  obtain ⟨c,mat,_,t⟩ := twin_realization hk ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn)) e he
  exact ⟨c,mat.1,mat.2,fun emb => no (copy_split_one t emb)⟩

theorem chain_upper {k : ℕ} (hk : 28 ≤ k) :
    ∃ N : ℕ, IsLeast {n | Universal univ Chain k n} N ∧
      (N:ℝ) < 100 * smallScale k + 1 := by
  apply least_upper
  intro n hn e he
  obtain ⟨c,mat,_,t⟩ := twin_realization hk ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn)) e he
  exact ⟨c,mat.1,mat.2,chain_free mat.1 t⟩

theorem flower_order : TriangleOrder univ Flower := by
  obtain ⟨_,_,cov,q,cy⟩ := flower_cert
  exact pattern_order (Frame.ends (by simp) q (by decide)).pattern cy cov

theorem separation (M : ℝ) (hm : 0 ≤ M) :
    ∀ᶠ k : ℕ in atTop, ∃ P Q : ℕ, IsLeast {n | Universal univ Flower k n} P ∧
      IsLeast {n | Universal univ Chain k n} Q ∧ M * (Q:ℝ) < P := by
  obtain ⟨L,hL,ev⟩ := flower_order
  filter_upwards [ev,eventually_ge_atTop 28,smaller (M*L) (by positivity)] with k a hk ratio
  obtain ⟨P,hp,lo,_⟩ := a
  obtain ⟨Q,hq,up⟩ := chain_upper hk
  refine ⟨P,Q,hp,hq,lt_trans ?_ lo⟩
  rw [lt_div_iff₀ (by exact_mod_cast hL : (0:ℝ) < L)]
  linarith only [ratio,mul_le_mul_of_nonneg_left up.le (by positivity : (0:ℝ) ≤ M*L)]

end Graph
end Rainbow
