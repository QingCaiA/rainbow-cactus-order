import Rainbow.UpperCuts

/-!
# A cut plan with equal packets

Reserve one colour for a clique of order t. For the remaining counts
we need x packets of size t in addition to a cut plan on x vertices.
A reserve of k cliques of order r, with t edges each, absorbs the
remainders after selecting packets.
-/

open Finset
namespace Rainbow
open Cuts

variable {k x t r : ℕ}

private def packets (x t : ℕ) : Pool k :=
  fun e => ∃ g : Money k, (∑ i, g i) = x ∧ ∀ i, e i = g i*t

private theorem mix_packets {P : Pool k} {m : ℕ} {e w : Money k}
    (p : many m r emptyPool e) (q : P w) :
    many m r P (fun i => e i + w i) := by
  induction m generalizing e with
  | zero =>
    have he : e = 0 := p
    simpa [many,he] using q
  | succ m ih =>
    obtain ⟨f,g,pf,pg,eq⟩ := p
    exact ⟨f,_,pf,ih pg,fun i => by simp only [eq,add_assoc]⟩

private theorem take_packets (ht : 0 < t) (x : ℕ) (e : Money k)
    (he : (∑ i, e i) = k*t+x*t) :
    ∃ u g : Money k, (∑ i, u i) = k*t ∧ (∑ i, g i) = x ∧ ∀ i, e i = u i + g i*t := by
  induction x generalizing e with
  | zero => exact ⟨e,0,by simpa using he,by simp,by simp⟩
  | succ x ih =>
    rw [Nat.succ_mul] at he
    obtain ⟨i,hi⟩ := afford (e := e) (d := t) (by omega)
    have fit : t ≤ e i := by omega
    obtain ⟨u,g,us,gs,eq⟩ := ih (spend e i t) (by have := spent fit; omega)
    refine ⟨u,fun j => g j + if j = i then 1 else 0,us,?_,?_⟩
    · simp [sum_add_distrib,Finset.sum_ite_eq',gs]
    · intro j
      have re := refund fit j
      rw [eq] at re
      rw [add_mul,← add_assoc]
      by_cases hji : j = i <;> simpa [hji] using re.symm

private theorem packet_clusters (ht : t = edges r) (pos : 0 < t) (x : ℕ) :
    ready (many k r (packets (k := k) x t)) (k*t+x*t) := by
  intro e he
  obtain ⟨u,g,us,gs,eq⟩ := take_packets pos x e he
  have p := clusters k r u (by rwa [← ht])
  have q : packets x t (fun i => g i*t) := ⟨g,gs,fun _ => rfl⟩
  rw [funext eq]
  exact mix_packets p q

/-- Separate r vertices at a time. The large remaining clique pays
for the monochromatic cut by averaging over the k balances. -/
private theorem packet_cuts (hk : 1 ≤ k) (hr : 2 ≤ r) (ht : t = edges r)
    (pos : 0 < t) (cap : k*k ≤ x*t) (n : ℕ) (hn : 7*k*r ≤ n)
    (m j : ℕ) (count : m+j=k) :
    ready (add (n+m*r) (many j r (packets (k := k) x t)))
      (edges (n+m*r) + (j*t+x*t)) := by
  induction m generalizing j with
  | zero =>
    have hj : j = k := by omega
    subst j
    exact stars (packet_clusters ht pos x) (.inl (by omega))
  | succ m ih =>
    rw [Nat.succ_mul,← add_assoc]
    let a := n + m*r
    have room : 2*(k*r)+1 < a := by
      have z : 2 ≤ k*r := by simpa using Nat.mul_le_mul hk hr
      rw [mul_assoc] at hn
      unfold a
      omega
    have large : k*(a*r) < edges a := by
      have p : 0 < a := by omega
      linarith only [twice a,Nat.mul_lt_mul_of_pos_left room p]
    intro e he
    change (∑ i, e i) = edges (a+r) + (j*t+x*t) at he
    rw [cross,← ht] at he
    obtain ⟨i,hi⟩ := afford (e := e) (d := a*r) (by omega)
    have pay : a*r ≤ e i := by omega
    apply splitCut pay
    apply ih (j+1) (by omega)
    rw [Nat.succ_mul]
    change (∑ z, spend e i (a*r) z) = edges a + (j*t+t+x*t)
    have := spent pay
    omega

private theorem clique_cost (hk : 1 ≤ k) (hr : 2 ≤ r) (ht : t = edges r)
    (pos : 0 < t) (hx : 8*k*r ≤ x) (small : t ≤ k) :
    k*edges t < edges (x+t) := by
  have kt : 2 ≤ k*r := by simpa using Nat.mul_le_mul hk hr
  rw [mul_assoc] at hx
  have kr : k*r ≤ x := by omega
  have tr : t ≤ r*r := by have := twice r; omega
  have budget : k*t*t ≤ x*x := by
    calc
      _ ≤ k*k*(r*r) := Nat.mul_le_mul (Nat.mul_le_mul_left k small) tr
      _ = (k*r)*(k*r) := by ring
      _ ≤ _ := Nat.mul_le_mul kr kr
  have xt : x ≤ x*t := by simpa using Nat.mul_le_mul_left x pos
  have xp : 0 < x := by omega
  have eq := congrArg (fun n : ℕ => k*n) (twice t)
  dsimp only at eq
  linarith only [eq,twice x,cross x t,budget,xt,xp,Nat.zero_le (k*t),Nat.zero_le (edges t)]

/-- Realize every count vector as a cut plan on x vertices, one
packet of t edges per vertex, and a single-colour clique of order t. -/
theorem bundle_plan {k x t r : ℕ} (hk : 1 ≤ k) (hr : 2 ≤ r) (ht : t = r.choose 2)
    (hx : 8*k*r ≤ x) (cap : k*k ≤ x*t) (small : t ≤ k) (e : Fin k → ℕ)
    (he : (∑ i, e i) = (x+t).choose 2) :
    ∃ f g : Fin k → ℕ, ∃ j : Fin k, Plan x f ∧ (∑ i, g i) = x ∧
      ∀ i, e i = f i + g i*t + if i = j then t.choose 2 else 0 := by
  change t = edges r at ht
  change (∑ i, e i) = edges (x+t) at he
  have pos : 0 < t := by
    rw [ht]
    exact Nat.choose_pos hr
  obtain ⟨j,hj⟩ := afford (e := e) (d := edges t) (by
    rw [he]
    exact clique_cost hk hr ht pos hx small)
  have fit : edges t ≤ e j := by omega
  rw [mul_assoc] at hx
  have hn : 7*k*r ≤ x-k*r := by rw [mul_assoc]; omega
  have all := packet_cuts hk hr ht pos cap (x-k*r) hn k 0 (by omega)
  rw [Nat.sub_add_cancel (show k*r ≤ x by omega),zero_mul,zero_add] at all
  have total : (∑ i, spend e j (edges t) i) = edges x + x*t := by
    have := spent fit
    rw [cross] at he
    omega
  obtain ⟨f,w,p,⟨g,gs,eq⟩,loc⟩ := all _ total
  refine ⟨f,g,j,p,gs,fun i => ?_⟩
  have re := refund fit i
  rw [loc,eq] at re
  exact re.symm

end Rainbow
