import Rainbow.Pattern

/-! The least eventual threshold, with undirected non-induced copies. -/
open Finset Filter
namespace Rainbow.Graph
variable {W : Type*} [DecidableEq W] {X R K : Finset W} {E D : Finset (W × W)}
    {G : W → W → Prop} {l m n : ℕ} {a b s : ℕ → W}

/-- Bounds on the least starting order. Quantifiers over all larger hosts
and all labelled distributions are in Graph.Universal. -/
def TriangleOrder (X : Finset W) (G : W → W → Prop) : Prop :=
  ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
    IsLeast {n | Universal X G k n} N ∧ scale k / L < N ∧ (N:ℝ) ≤ 801*scale k

theorem pattern_order (p : Pattern X E) (cy : Cyclic X E) (cov : Covers G X E) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
      IsLeast {n | Universal X G k n} N ∧ scale k / L < N ∧ (N:ℝ) ≤ 801*scale k := by
  classical
  simp_rw [universal_iff cov p.info.2.2]
  obtain ⟨L,hL,hit⟩ := pattern_forcing (X.card*2+3) (by omega)
  refine ⟨L,hL,?_⟩
  filter_upwards [cyclic_upper cy,hit,scale_large.eventually (eventually_ge_atTop 1)]
    with k up hl hs
  have ex : ∃ N : ℕ, Rainbow.Universal X E k N := ⟨_,up⟩
  refine ⟨Nat.find ex,Nat.isLeast_find ex,?_,?_⟩
  · apply (Nat.floor_lt (by positivity)).mp
    by_contra! low
    obtain ⟨w,ws,_,force⟩ := hl
    obtain ⟨c,sym,mass_eq,free⟩ := Nat.find_spec ex _ low w ws
    exact free (force c ⟨sym,mass_eq⟩ W X E (by omega) p)
  · have hn : (Nat.find ex : ℝ) ≤ ↑⌈800 * scale k⌉₊ := Nat.cast_le.mpr (Nat.find_min' ex up)
    have z := Nat.ceil_lt_add_one (by positivity : 0 ≤ 800 * scale k)
    linarith only [hn,z,hs]

/-- A bouquet of any number of arbitrary cycle lengths (nonempty). -/
theorem bouquet_order {v : W} (q : EndBouquets 0 (fun _ => v) X E)
    (larger : X ≠ {v}) (cov : Covers G X E) : TriangleOrder X G := by
  have ai : Set.InjOn (fun _ : ℕ => v) ↑(range (0+1)) := by simp
  exact pattern_order (Frame.ends ai q (by decide)).pattern
    (q.cyclic (by simpa using larger)) cov

/-- A path, possibly trivial, with arbitrary flowers at both ends.
Only length two is excluded here. -/
theorem end_order (ai : Set.InjOn s ↑(range (l+1))) (q : EndBouquets l s X E)
    (notTwo : l ≠ 2) (larger : X ≠ (range (l+1)).image s)
    (cov : Covers G X E) : TriangleOrder X G :=
  pattern_order (Frame.ends ai q notTwo).pattern (q.cyclic larger) cov

/-- Any number of petals at the initial end, one at the terminal end.
No restriction on the path length. -/
theorem single_order (ai : Set.InjOn s ↑(range (l+1))) (q : OneEndBouquets l s X E)
    (cov : Covers G X E) : TriangleOrder X G :=
  pattern_order (Frame.single ai q).pattern q.cyclic cov

/-- The two lengths and the joining distance are independent. Distance
zero identifies the specified vertices. One gives an ordinary bridge. -/
theorem two_cycles (si : Set.InjOn s ↑(range (l+1)))
    (hm : 3 ≤ m) (ca : a m = a 0) (ia : Set.InjOn a ↑(range m)) (ra : a 0 = s 0)
    (hn : 3 ≤ n) (cb : b n = b 0) (ib : Set.InjOn b ↑(range n)) (rb : b 0 = s l)
    (fb : ∀ i < n, i ≠ 0 → b i ∉ (range (l+1)).image s)
    (fa : ∀ i < m, i ≠ 0 → a i ∉ (range (l+1)).image s ∪ (range n).image b)
    (cov : Covers G ((range (l+1)).image s ∪ (range n).image b ∪ (range m).image a)
      (stemEdges l s ∪ ringEdges n b ∪ ringEdges m a)) :
    TriangleOrder ((range (l+1)).image s ∪ (range n).image b ∪ (range m).image a) G :=
  single_order si ((OneEndBouquets.start hn b cb ib rb fb).add hm a ca ia ra fa) cov

/-- Simultaneous arbitrary bouquets at the original vertices of a forest
whose edges have each been replaced by paths of at least three edges. -/
theorem garden_order (g : Grove R K D) (p : Garden R K D X E)
    (larger : X ≠ K) (cov : Covers G X E) : TriangleOrder X G :=
  pattern_order (Frame.forest g p).pattern ((p.bouquets g).cyclic larger) cov

end Rainbow.Graph
