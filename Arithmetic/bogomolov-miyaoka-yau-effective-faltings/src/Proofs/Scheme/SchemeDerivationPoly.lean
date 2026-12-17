import Proofs.General.AuxDefs39
import Proofs.LocalRing.LocalRingAlgHomSubringMem

noncomputable section
namespace aux_sym_5167.AuxNs99
open Polynomial CategoryTheory AlgebraicGeometry AuxNs2369
open scoped Classical Polynomial.Bivariate

namespace SchemeDerivationNs

section
variable {F : Type} [Field F] {C C' : Subring F} {x x' : F}

theorem aux_lem_133 (h : subringDef_37 C x) (h' : subringDef_37 C x') : subringDef_37 C (x * x') :=
  ⟨mul_ne_zero h.1 h'.1, mul_mem h.2.1 h'.2.1, by rw [mul_inv]; exact mul_mem h.2.2 h'.2.2⟩

theorem aux_lem_15727 (h : subringDef_37 C x) : subringDef_37 C x⁻¹ := ⟨inv_ne_zero h.1, h.2.2, by rw [inv_inv]; exact h.2.1⟩

theorem aux_lem_121 (h : subringDef_37 C x) (n : ℕ) : subringDef_37 C (x ^ n) :=
  ⟨pow_ne_zero _ h.1, pow_mem h.2.1 _, by rw [← inv_pow]; exact pow_mem h.2.2 _⟩

theorem aux_lem_17327 (h : subringDef_37 C x) (le : C ≤ C') : subringDef_37 C' x := ⟨h.1, le h.2.1, le h.2.2⟩

theorem aux_lem_3674 (h : subringDef_37 C (x * x')) (a : x ∈ C) (a' : x' ∈ C) : subringDef_37 C x' := by
  have := mul_ne_zero_iff.1 h.1
  refine ⟨this.2, a', ?_⟩
  have e : x'⁻¹ = x * (x * x')⁻¹ := by rw [mul_inv, mul_inv_cancel_left₀ this.1]
  rw [e]
  exact mul_mem a h.2.2

variable (M : AuxNs4790 F) {y : M.X} {f : M.X.functionField}

theorem aux_iff_lem_47 : f ∈ aux_sym_5398 y ↔ M.ι f ∈ M.AuxStruct4 y :=
  ⟨fun h => ⟨f, h, rfl⟩, fun ⟨_, h, e⟩ => M.ι.injective e ▸ h⟩

theorem aux_iff_lem_1376 : AuxNs5534 y f ↔ subringDef_37 (M.AuxStruct4 y) (M.ι f) := by
  rw [AuxNs5534, subringDef_37, aux_iff_lem_47 M, aux_iff_lem_47 M, map_inv₀, _root_.map_ne_zero]

theorem aux_lem_47 {ι : Type} (s : Finset ι) (w : ι → F) (h : ∀ i ∈ s, w i ∈ M.AuxStruct4 y) (e : ∑ i ∈ s, w i = 1) :
    ∃ i ∈ s, subringDef_37 (M.AuxStruct4 y) (w i) := by
  have : ∀ i, ∃ a : M.X.presheaf.stalk y, i ∈ s → M.ι (algebraMap _ _ a) = w i := fun i => by
    by_cases hi : i ∈ s
    · obtain ⟨_, ⟨a, rfl⟩, e⟩ := h i hi
      exact ⟨a, fun _ => e⟩
    · exact ⟨0, fun t => (hi t).elim⟩
  choose a ha using this
  have e' : ∑ i ∈ s, a i = 1 := AuxNs409.aux_sym_6782.aux_injective_lem_2 y (M.ι.injective (by
    rw [map_sum, map_sum, map_one, map_one, ← e]
    exact Finset.sum_congr rfl ha))
  obtain ⟨i, hi, u⟩ := IsLocalRing.exists_of_isUnit_sum (e' ▸ isUnit_one : IsUnit (∑ i ∈ s, a i))
  exact ⟨i, hi, ha i hi ▸ (aux_iff_lem_1376 M).1 ((AuxNs409.aux_sym_6782.alg_hom_iff_lem_11 _).2 u)⟩

end

variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ} {Q : Fin m → aux_sym_6463.V.aux_sym_360 K L} {d : Derivation K L L}
  {k : ℕ} {A : AuxStruct20 Q d k}

theorem aux_mem_lem_1421 (c : AuxStruct121 K L m) {C : Subring L} (p : K[X][Y]) (h : ∀ i j, algebraMap K L ((p.coeff i).coeff j) ∈ C)
    (hφ : c.φ ∈ C) (hz : c.z ∈ C) : c.val p ∈ C := by
  rw [AuxStruct121.val, p.as_sum_range_C_mul_X_pow, map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_mul, map_pow, aevalAeval_C, aevalAeval_Y, aeval_eq_sum_range]
  refine mul_mem (sum_mem fun j _ => ?_) (pow_mem hz _)
  rw [Algebra.smul_def]
  exact mul_mem (h i j) (pow_mem hφ _)

theorem aux_lem_535 (Δ : aux_sym_2482 K L m) {R : Subring K} {x : L} (h : AuxNs1362 R Δ.e x) (b : Bool) :
    x / Δ.u b ∈ Δ.ring R b := by
  obtain ⟨a, ha, rfl⟩ := h
  rw [Finset.sum_div]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def, mul_div_assoc]
  exact mul_mem (alg_hom_mem_of_subring_lem (ha i)) (aux_sym_6336 ⟨i, rfl⟩)

theorem clear (Δ : aux_sym_2482 K L m) {R : Subring K} {b : Bool} (h : AuxNs1362 R Δ.e (Δ.u b)) (h0 : Δ.u b ≠ 0) {β : L}
    (hβ : β ∈ Δ.ring R b) : ∃ N : ℕ, ∀ b', β * (Δ.u b / Δ.u b') ^ N ∈ Δ.ring R b' := by
  have t := aux_lem_535 Δ h
  induction hβ using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨a, ha, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨0, fun b' => by rw [pow_zero, mul_one]; exact alg_hom_mem_of_subring_lem ha⟩
    · exact ⟨1, fun b' => by rw [pow_one, div_mul_div_cancel₀ h0]; exact aux_sym_6336 ⟨i, rfl⟩⟩
  | zero => exact ⟨0, fun b' => by rw [zero_mul]; exact zero_mem _⟩
  | one => exact ⟨0, fun b' => by rw [pow_zero, mul_one]; exact one_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨n', hn'⟩ := hy
    refine ⟨n + n', fun b' => ?_⟩
    convert add_mem (mul_mem (hn b') (pow_mem (t b') n')) (mul_mem (hn' b') (pow_mem (t b') n)) using 1
    ring
  | neg x _ hx => exact hx.imp fun n hn b' => by rw [neg_mul]; exact neg_mem (hn b')
  | mul x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨n', hn'⟩ := hy
    refine ⟨n + n', fun b' => ?_⟩
    convert mul_mem (hn b') (hn' b') using 1
    ring

variable (S : AuxStruct22 A) {l : L} {g : S.X.X → S.X.X.functionField} (hg : S.AuxNs6 l g fun c => c.aux_decl_95 Q d)
  {j : Fin A.n} (hj : j ∈ A.J)

include hj in
theorem aux_iff_lem_963 {b : Bool} {y : S.X.X} : y ∈ S.U j b ↔ (A.Δ j).ring (aux_sym_172 A.ρ j) b ≤ S.X.AuxStruct4 y :=
  ((S.aux_sym_7565 j hj).2.1 b).2.2.2 y

include hj in
theorem aux_mem_lem_2733 {y : S.X.X} (h : S.π y ∈ S.V j) : ∃ b, y ∈ S.U j b := by
  have : y ∈ S.π ⁻¹ᵁ S.V j := h
  rw [(S.aux_sym_7565 j hj).2.2] at this
  exact (TopologicalSpace.Opens.mem_sup.1 this).elim (fun t => ⟨_, t⟩) fun t => ⟨_, t⟩

include hg hj

theorem aux_sym_9916 {b : Bool} {y : S.X.X} (hy : y ∈ S.U j b) :
    subringDef_37 (S.X.AuxStruct4 y) ((A.Δ j).u b / (l * S.X.ι (g y)) ^ k) ∧ l ≠ 0 ∧ S.X.ι (g y) ≠ 0 ∧ (A.Δ j).u b ≠ 0 := by
  have le := (aux_iff_lem_963 S hj).1 hy
  have G := A.good j hj
  obtain ⟨β, hβ, e⟩ := G.cover b
  have aux_sym_6589 : ∀ c ∈ (A.Δ j).aux_sym_10633 b, c.φ ∈ S.X.AuxStruct4 y ∧ c.z ∈ S.X.AuxStruct4 y ∧ c.val c.h ∈ S.X.AuxStruct4 y := fun c hc => by
    obtain ⟨e1, gc, hz, -⟩ := G.aux_sym_7565 b c hc
    have hφ : c.φ ∈ S.X.AuxStruct4 y := e1 ▸ le (G.mem b).2
    exact ⟨hφ, le hz, aux_mem_lem_1421 c _ (fun i i' => le (alg_hom_mem_of_subring_lem (gc.coeff i i').2)) hφ (le hz)⟩
  obtain ⟨c, hc, u⟩ := aux_lem_47 S.X _ _ (fun c hc => mul_mem (le (hβ c)) (aux_sym_6589 c hc).2.2) e
  have u' := aux_lem_3674 u (le (hβ c)) (aux_sym_6589 c hc).2.2
  have lc : c.ring (aux_sym_172 A.ρ j) ≤ S.X.AuxStruct4 y := aux_lem_7105.2 ⟨fun a ha => le (alg_hom_mem_of_subring_lem ha), by
    rintro _ (rfl | rfl | rfl)
    exacts [(aux_sym_6589 c hc).1, (aux_sym_6589 c hc).2.1, u'.2.2]⟩
  have u1 := hg j hj b c hc y lc
  have aux_sym_8753 := aux_lem_17327 (G.aux_sym_7565 b c hc).2.2.2.2 lc
  have n1 := div_ne_zero_iff.1 u1.1
  have aux_sym_6544 := mul_ne_zero_iff.1 n1.1
  refine ⟨?_, aux_sym_6544.1, aux_sym_6544.2, (div_ne_zero_iff.1 aux_sym_8753.1).1⟩
  convert aux_lem_133 aux_sym_8753 (aux_lem_15727 (aux_lem_121 u1 k)) using 1
  rw [div_pow, inv_div, div_mul_div_cancel₀ (pow_ne_zero _ n1.2)]

theorem aux_lem_15996 (b : Bool) : ∃ w, S.X.ι w = (A.Δ j).u b / l ^ k := by
  obtain ⟨⟨-, ⟨w, -, e⟩, -⟩, -, n, -⟩ := aux_sym_9916 S hg hj ((S.aux_sym_7565 j hj).2.1 b).2.1
  refine ⟨w * g (genericPoint _) ^ k, ?_⟩
  rw [map_mul, map_pow, e, mul_pow, ← div_div, div_mul_cancel₀ _ (pow_ne_zero _ n)]

omit hj

theorem aux_sym_7363 (hk : 0 < k) : schemeDef_130 S.π g := by
  intro O y hO
  obtain ⟨j, hj, hV⟩ := S.cover (S.π y)
  obtain ⟨b, hy⟩ := aux_mem_lem_2733 S hj hV
  obtain ⟨hU, hη, hA, -⟩ := (S.aux_sym_7565 j hj).2.1 b
  obtain ⟨a, aux_sym_7411, aux_sym_7712⟩ := hU.exists_basicOpen_le ⟨y, hO⟩ hy
  obtain ⟨w, hw⟩ := aux_lem_15996 S hg hj b
  let β : S.X.X.functionField := S.X.X.presheaf.germ _ _ hη a
  have hβ : S.X.ι β ∈ (A.Δ j).ring (aux_sym_172 A.ρ j) b := by
    have : S.X.ι β ∈ S.X.ι '' aux_decl_58 (S.U j b) := ⟨_, ⟨hη, a, rfl⟩, rfl⟩
    rwa [hA] at this
  have key : ∀ z ∈ S.U j b, subringDef_37 (S.X.AuxStruct4 z) (S.X.ι β) ↔ z ∈ S.X.X.basicOpen a := fun z hz => by
    rw [← aux_iff_lem_1376, Scheme.mem_basicOpen _ a z hz, ← AuxNs409.aux_sym_6782.alg_hom_iff_lem_11,
      AuxNs409.aux_sym_6782.alg_hom_lem_148 hz hη]
  have hu := ((A.good j hj).mem b).1
  obtain ⟨N, hN⟩ := clear _ hu (aux_sym_9916 S hg hj hy).2.2.2 hβ
  have e : ∀ z, S.X.ι (β * w ^ (N + 1) / g z ^ (k * (N + 1))) =
      ((A.Δ j).u b / (l * S.X.ι (g z)) ^ k) ^ (N + 1) * S.X.ι β := fun z => by
    rw [map_div₀, map_mul, map_pow, map_pow, hw, pow_mul, mul_div_assoc, ← div_pow, div_div, ← mul_pow, mul_comm]
  refine ⟨k * (N + 1), by positivity, S.V j, β * w ^ (N + 1), hV, ?_, fun z hz => ?_⟩
  · rw [aux_iff_lem_1376, e]
    exact aux_lem_133 (aux_lem_121 (aux_sym_9916 S hg hj hy).1 _) ((key y hy).2 aux_sym_7712)
  obtain ⟨b', hz⟩ := aux_mem_lem_2733 S hj hz
  obtain ⟨u, -, -, n⟩ := aux_sym_9916 S hg hj hz
  have le := (aux_iff_lem_963 S hj).1 hz
  have e' : ((A.Δ j).u b / (l * S.X.ι (g z)) ^ k) ^ (N + 1) * S.X.ι β =
      ((A.Δ j).u b' / (l * S.X.ι (g z)) ^ k) ^ (N + 1) * (S.X.ι β * ((A.Δ j).u b / (A.Δ j).u b') ^ N) *
        ((A.Δ j).u b / (A.Δ j).u b') := by
    rw [← div_mul_div_cancel₀ n (a := (A.Δ j).u b) (c := (l * S.X.ι (g z)) ^ k), mul_pow]
    generalize (A.Δ j).u b / (A.Δ j).u b' = t
    generalize (A.Δ j).u b' / (l * S.X.ι (g z)) ^ k = t'
    ring
  have m1 := mul_mem (pow_mem u.2.1 (N + 1)) (le (hN b'))
  have aux_sym_1112 := le (aux_lem_535 _ hu b')
  rw [aux_iff_lem_47, aux_iff_lem_1376, e]
  refine ⟨e' ▸ mul_mem m1 aux_sym_1112, fun hs => ?_⟩
  have aux_sym_10534 := aux_lem_3674 (e' ▸ hs) m1 aux_sym_1112
  have aux_sym_10669 : z ∈ S.U j b := (aux_iff_lem_963 S hj).2 (aux_lem_7105.2 ⟨fun a ha => le (alg_hom_mem_of_subring_lem ha), by
    rintro _ ⟨i, rfl⟩
    have := mul_mem (le (aux_sym_6336 ⟨i, rfl⟩)) aux_sym_10534.2.2
    rwa [inv_div, div_mul_div_cancel₀ n] at this⟩)
  exact aux_sym_7411 ((key z aux_sym_10669).1 (aux_lem_3674 hs (pow_mem (aux_sym_9916 S hg hj aux_sym_10669).1.2.1 _) ((aux_iff_lem_963 S hj).1 aux_sym_10669 hβ)))

theorem aux_decl_393 : ∃ (n n' : ℕ) (s : Fin n → _) (r : Fin n' → _), aux_decl_163 g s r k := by
  obtain ⟨j₀, h₀, -⟩ := S.cover (S.π (genericPoint _))
  have r₀ : algebraMap K L (A.r j₀) ≠ 0 := (_root_.map_ne_zero _).2 (A.ne j₀ h₀).2
  choose w hw using fun x : A.J × Bool => aux_lem_15996 S hg x.1.2 x.2
  have : ∀ x : A.J × Bool, ∃ r, S.X.ι r = algebraMap K L (A.r x.1) / algebraMap K L (A.r j₀) := fun x => by
    obtain ⟨r, -, e⟩ := (aux_iff_lem_963 S h₀).1 ((S.aux_sym_7565 j₀ h₀).2.1 false).2.1 (alg_hom_mem_of_subring_lem (A.glue j₀ h₀ _ x.1.2).1)
    exact ⟨r, e.trans (map_div₀ _ _ _)⟩
  choose r hr using this
  let τ := (Fintype.equivFin (A.J × Bool)).symm
  refine ⟨_, _, fun i => r (τ i) * w (τ i), fun i => r (τ i), fun y => ?_⟩
  obtain ⟨j, hj, hV⟩ := S.cover (S.π y)
  obtain ⟨b, hy⟩ := aux_mem_lem_2733 S hj hV
  obtain ⟨u, n1, aux_sym_6544, aux_sym_1186⟩ := aux_sym_9916 S hg hj hy
  have le := (aux_iff_lem_963 S hj).1 hy
  have rj : algebraMap K L (A.r j) ≠ 0 := (_root_.map_ne_zero _).2 (A.ne j hj).2
  let x : A.J × Bool := (⟨j, hj⟩, b)
  have e1 : ∀ x', S.X.ι ((r x * w x)⁻¹ * (r x' * w x')) = ((A.r x'.1 / A.r j) • (A.Δ x'.1).u x'.2) / (A.Δ j).u b := by
    intro x'
    simp only [map_mul, map_inv₀, hr, hw, Algebra.smul_def, map_div₀, x]
    field_simp
  have e2 : ∀ x', S.X.ι ((r x * w x)⁻¹ * g y ^ k * r x') =
      ((A.Δ j).u b / (l * S.X.ι (g y)) ^ k)⁻¹ * algebraMap K L (A.r x'.1 / A.r j) := by
    intro x'
    simp only [map_mul, map_inv₀, hr, hw, map_pow, map_div₀, x, mul_pow]
    field_simp
  refine ⟨(r x * w x)⁻¹, ⟨fun i => ?_, τ.symm x, ?_⟩, fun i => ?_, τ.symm x, ?_⟩
  · rw [aux_iff_lem_47, e1]
    exact le (aux_lem_535 _ ((A.glue j hj _ (τ i).1.2).2.2 _) b)
  · rw [aux_iff_lem_1376, e1, τ.apply_symm_apply, div_self (A.ne j hj).2, one_smul, div_self aux_sym_1186]
    exact ⟨one_ne_zero, one_mem _, by rw [inv_one]; exact one_mem _⟩
  · rw [aux_iff_lem_47, e2]
    exact mul_mem u.2.2 (le (alg_hom_mem_of_subring_lem (A.glue j hj _ (τ i).1.2).1))
  · rw [aux_iff_lem_1376, e2, τ.apply_symm_apply, div_self (A.ne j hj).2, map_one, mul_one]
    exact aux_lem_15727 u

end SchemeDerivationNs

theorem aux_lem_15629 (_h : AuxStruct164) : auxDef_5122 := fun _ _ _ _ _ _ _ _ _ _ _ _ _ S _ hk _ _ hg =>
  ⟨SchemeDerivationNs.aux_sym_7363 S hg hk, SchemeDerivationNs.aux_decl_393 S hg⟩

end aux_sym_5167.AuxNs99
