import Proofs.MvPolynomial.MvpolyMatrixIdeal30

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.C
open Matrix Complex aux_sym_9078 Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ}
open Finsupp (degree mapDomain)

section
variable {κ : Type} (x : κ → ℂ)
def aux_sym_1403 (β : κ →₀ ℕ) : ℂ := β.prod fun k e => x k ^ e
@[simp] theorem aux_eq_lem_5117 : aux_sym_1403 x 0 = 1 := rfl
@[simp] theorem aux_eq_lem_2507 (β β' : κ →₀ ℕ) : aux_sym_1403 x (β + β') = aux_sym_1403 x β * aux_sym_1403 x β' :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _
@[simp] theorem finsupp_eq_lem_18 (k : κ) (e : ℕ) : aux_sym_1403 x (Finsupp.single k e) = x k ^ e := Finsupp.prod_single_index (pow_zero _)
theorem aux_eq_lem_9712 (n : ℕ) (β : κ →₀ ℕ) : aux_sym_1403 x (n • β) = aux_sym_1403 x β ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, aux_eq_lem_2507, ih, pow_succ]
theorem sum_prod_eq_of_finset_lem_2 {ι : Type} (s : Finset ι) (f : ι → κ →₀ ℕ) : aux_sym_1403 x (∑ i ∈ s, f i) = ∏ i ∈ s, aux_sym_1403 x (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s h ih => rw [Finset.sum_cons, Finset.prod_cons, aux_eq_lem_2507, ih]
theorem eq_of_complex_lem_632 (y : κ → ℂ) (β : κ →₀ ℕ) : aux_sym_1403 (fun k => x k * y k) β = aux_sym_1403 x β * aux_sym_1403 y β := by
  simp only [aux_sym_1403, mul_pow, Finsupp.prod_mul]
theorem eq_of_complex_lem_480 (s : ℂ) (β : κ →₀ ℕ) : aux_sym_1403 (s • x) β = s ^ degree β * aux_sym_1403 x β := by
  induction β using Finsupp.induction_linear with
  | zero => simp
  | add a b h h' => rw [aux_eq_lem_2507, aux_eq_lem_2507, h, h', map_add, pow_add]; ring
  | single k e => simp [mul_pow]
theorem aux_eq_lem_2940 {κ' : Type} (f : κ' → κ) (β : κ' →₀ ℕ) : aux_sym_1403 x (mapDomain f β) = aux_sym_1403 (fun k => x (f k)) β :=
  Finsupp.prod_mapDomain_index (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _
theorem eval_eq_of_complex_lem_14 (β : κ →₀ ℕ) (a : ℂ) : eval x (monomial β a) = a * aux_sym_1403 x β := eval_monomial
variable {x}
theorem aux_iff_lem_1413 {β : κ →₀ ℕ} : aux_sym_1403 x β ≠ 0 ↔ ∀ k ∈ β.support, x k ≠ 0 :=
  Finset.prod_ne_zero_iff.trans (forall₂_congr fun _ h => pow_ne_zero_iff (Finsupp.mem_support_iff.1 h))
theorem aux_lem_7989 {ι : Type} {α : ι → κ →₀ ℕ} {N : ℕ} (h : ∀ i, degree (α i) = N) {y : κ → ℂ} (p : aux_sym_5591 x y) :
    aux_sym_5591 (aux_sym_176 α x) (aux_sym_176 α y) := by
  obtain ⟨s, s0, rfl⟩ := p
  exact ⟨s ^ N, pow_ne_zero _ s0, funext fun i => h i ▸ eq_of_complex_lem_480 x s (α i)⟩
end

theorem aux_sym_1516 {O : Type} [Fintype O] (G : Set (O → ℚ)) (y : O → ℂ) (aux_sym_3129 : ∀ o, y o ≠ 0)
    (h : ∀ p q : O → ℕ, (∀ v ∈ G, ∑ o, (p o : ℚ) * v o = ∑ o, (q o : ℚ) * v o) → ∏ o, y o ^ p o = ∏ o, y o ^ q o) :
    ∃ w ∈ Submodule.span ℂ ((fun (v : O → ℚ) o => (v o : ℂ)) '' G), ∀ o, y o = ex (w o) := by
  choose w hw using fun o => (⟨_, log_eq_of_complex_lem_4 (aux_sym_3129 o)⟩ : ∃ w, ex w = y o)
  have e : ∀ (R : Type) [CommRing R] (a : O → ℤ) (v : O → R), ∑ o, (a o : R) * v o =
      ∑ o, ((a o).toNat : R) * v o - ∑ o, ((-a o).toNat : R) * v o := fun R _ a v => by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun o _ => by
      rw [← sub_mul, ← Int.cast_natCast, ← Int.cast_natCast (-a o).toNat, ← Int.cast_sub, Int.toNat_sub_toNat_neg]
  obtain ⟨n, hn⟩ := aux_decl_343 G w fun a ha => by
    rw [e]
    refine aux_eq_lem_10596 ?_
    simp only [aux_lem_12981, eq_of_complex_lem_1085, hw]
    exact h _ _ fun v aux_sym_6589 => sub_eq_zero.1 ((e ℚ a v).symm.trans (ha v aux_sym_6589))
  exact ⟨_, hn, fun o => by rw [sub_eq_add_neg, aux_lem_32162, ← Int.cast_neg, aux_lem_5761, mul_one, hw]⟩

def aux_sym_2926 : (aux_sym_3063 g r M →₀ ℕ) →+ (aux_sym_6554 r → ℕ) := Finsupp.liftAddHom fun k => AddMonoidHom.single (fun _ => ℕ) k.1
@[simp] theorem aux_lem_25366 (k : aux_sym_3063 g r M) (e : ℕ) : aux_sym_2926 (Finsupp.single k e) = Pi.single k.1 e :=
  Finsupp.liftAddHom_apply_single _ _ _
def aux_decl_220 (c : aux_sym_6554 r → aux_sym_6119 g M) : (aux_sym_6554 r → ℕ) →+ (aux_sym_3063 g r M →₀ ℕ) :=
  ⟨⟨fun d => ∑ o, Finsupp.single (o, c o) (d o), by simp⟩, fun a b => by
    simp only [Pi.add_apply, Finsupp.single_add, Finset.sum_add_distrib]⟩
theorem finsupp_sum_eq_lem_11 (c : aux_sym_6554 r → aux_sym_6119 g M) (d : aux_sym_6554 r → ℕ) : aux_decl_220 c d = ∑ o, Finsupp.single (o, c o) (d o) := rfl
@[simp] theorem finsupp_eq_lem_155 (c : aux_sym_6554 r → aux_sym_6119 g M) (o : aux_sym_6554 r) (e : ℕ) : aux_decl_220 c (Pi.single o e) = Finsupp.single (o, c o) e := by
  rw [finsupp_sum_eq_lem_11, Finset.sum_eq_single o (fun b _ h => by simp [h]) (by simp), Pi.single_eq_same]
@[simp] theorem aux_eq_lem_2537 (c : aux_sym_6554 r → aux_sym_6119 g M) (d : aux_sym_6554 r → ℕ) : aux_sym_2926 (aux_decl_220 c d) = d := by
  simp only [finsupp_sum_eq_lem_11, map_sum, aux_lem_25366, Finset.univ_sum_single]
theorem prod_eq_of_complex_lem_3 (x : aux_sym_3063 g r M → ℂ) (c : aux_sym_6554 r → aux_sym_6119 g M) (d : aux_sym_6554 r → ℕ) : aux_sym_1403 x (aux_decl_220 c d) = ∏ o, x (o, c o) ^ d o := by
  simp only [finsupp_sum_eq_lem_11, sum_prod_eq_of_finset_lem_2, finsupp_eq_lem_18]
def wt {R : Type} [CommRing R] (v : aux_sym_6554 r → R) : (aux_sym_3063 g r M →₀ ℕ) →+ R :=
  ⟨⟨fun β => ∑ o, (aux_sym_2926 β o : R) * v o, by simp⟩, fun a b => by
    simp only [map_add, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]⟩
theorem sum_eq_lem_514 {R : Type} [CommRing R] (v : aux_sym_6554 r → R) (β : aux_sym_3063 g r M →₀ ℕ) : wt v β = ∑ o, (aux_sym_2926 β o : R) * v o := rfl
@[simp] theorem aux_eq_lem_7716 {R : Type} [CommRing R] (v : aux_sym_6554 r → R) (k : aux_sym_3063 g r M) (e : ℕ) :
    wt v (Finsupp.single k e) = e * v k.1 := by
  rw [sum_eq_lem_514, aux_lem_25366, Finset.sum_eq_single k.1 (fun b _ h => by simp [h]) (by simp), Pi.single_eq_same]
theorem aux_lem_13047 (v : aux_sym_6554 r → ℚ) (β : aux_sym_3063 g r M →₀ ℕ) : (β.sum fun k e => (e : ℚ) * v k.1) = wt v β := by
  conv_rhs => rw [← β.sum_single, map_finsuppSum]
  simp only [aux_eq_lem_7716]
theorem aux_sym_7558 (β : aux_sym_3063 g r M →₀ ℕ) : wt (1 : aux_sym_6554 r → ℚ) β = degree β := by
  rw [← aux_lem_13047]; simp [Finsupp.sum, Finsupp.degree_apply]
theorem eq_of_complex_lem_447 (w : aux_sym_6554 r → ℂ) (β : aux_sym_3063 g r M →₀ ℕ) : aux_sym_1403 (fun k => ex (w k.1)) β = ex (wt w β) := by
  induction β using Finsupp.induction_linear with
  | zero => simp [aux_eq_lem_5043]
  | add a b h h' => rw [aux_eq_lem_2507, h, h', map_add, aux_lem_32162]
  | single k e => simp [eq_of_complex_lem_1085]
def aux_sym_8218 (S : AuxNs4330 r ℚ) (o : aux_sym_6554 r) : ℚ := aux_sym_317 o ⬝ᵥ S *ᵥ aux_sym_317 o
def aux_sym_4202 (𝔲 : Sub r) : Set (aux_sym_6554 r → ℚ) := insert 1 (aux_sym_8218 '' 𝔲)
theorem aux_sym_7912 {𝔲 : Sub r} {β β' : aux_sym_3063 g r M →₀ ℕ} : sumDef_207 𝔲 β β' ↔ ∀ v ∈ aux_sym_4202 𝔲, wt v β = wt v β' := by
  rw [aux_sym_4202, Set.forall_mem_insert, Set.forall_mem_image, aux_sym_7558, aux_sym_7558, Nat.cast_inj]
  exact and_congr_right' (forall₂_congr fun S _ => by rw [← aux_lem_13047, ← aux_lem_13047]; rfl)
theorem aux_lem_28150 {𝔲 : Sub r} {β β' : aux_sym_3063 g r M →₀ ℕ} (h : aux_sym_2926 β = aux_sym_2926 β') : sumDef_207 𝔲 β β' :=
  aux_sym_7912.2 fun v _ => by rw [sum_eq_lem_514, sum_eq_lem_514, h]
theorem aux_eq_lem_11489 (S S' : aux_sym_3628 r) (o : aux_sym_6554 r) : aux_sym_78 (S + S') o = aux_sym_78 S o + aux_sym_78 S' o := by
  rw [aux_sym_78, aux_sym_78, aux_sym_78, add_mulVec, dotProduct_add, add_div]
theorem eq_of_complex_lem_476 (a : ℂ) (S : aux_sym_3628 r) (o : aux_sym_6554 r) : aux_sym_78 (a • S) o = a * aux_sym_78 S o := by
  rw [aux_sym_78, aux_sym_78, smul_mulVec, dotProduct_smul, smul_eq_mul, mul_div_assoc]
theorem aux_eq_lem_6847 (S : AuxNs4330 r ℚ) (o : aux_sym_6554 r) : aux_sym_78 (S.map Rat.cast) o = aux_sym_8218 S o / 2 := by
  simp [aux_sym_78, aux_sym_8218, dotProduct, mulVec]
theorem aux_eq_zero_lem_1032 (S : aux_sym_3628 r) : aux_sym_78 S none = 0 := by simp [aux_sym_78, aux_sym_317, dotProduct]
theorem aux_eq_lem_11803 (S : aux_sym_3628 r) (i : Fin r) (h) : aux_sym_78 S (some ⟨(i, i), h⟩) = S i i / 2 := by
  simp [aux_sym_78, aux_sym_317, dotProduct, mulVec, apply_ite (Rat.cast : ℚ → ℂ)]
theorem aux_eq_lem_6886 (S : aux_sym_3628 r) {i j : Fin r} (n : i ≠ j) (h) :
    aux_sym_78 S (some ⟨(i, j), h⟩) = (S i i + S i j + S j i + S j j) / 2 := by
  rw [aux_sym_78, show (fun k => (aux_sym_317 (some ⟨(i, j), h⟩) k : ℂ)) = Pi.single i 1 + Pi.single j 1 from funext fun k => by
    by_cases a : k = i
    · simp [aux_sym_317, a, n]
    · by_cases b : k = j <;> simp [aux_sym_317, a, b, n.symm]]
  simp [mulVec_add]
  ring
theorem eq_of_complex_lem_454 (w : aux_sym_6554 r → ℂ) : ∃ S : aux_sym_3628 r, S.IsSymm ∧ ∀ o, w o = w none + aux_sym_78 S o := by
  let u : Fin r → Fin r → ℂ := fun i j => w (some ⟨(min i j, max i j), min_le_max⟩) - w none
  have aux_sym_4960 : ∀ i j, u j i = u i j := fun i j => by simp only [u, min_comm j, max_comm j]
  refine ⟨Matrix.of fun i j => if i = j then 2 * u i i else u i j - u i i - u j j, ?_, ?_⟩
  · ext i j
    by_cases h : i = j
    · simp [h]
    · simp only [transpose_apply, of_apply, h, Ne.symm h, if_false, aux_sym_4960 i j]; ring
  · rintro (_ | ⟨⟨i, j⟩, h⟩)
    · rw [aux_eq_zero_lem_1032, add_zero]
    have : u i j = w (some ⟨(i, j), h⟩) - w none := by
      have h' : i ≤ j := h
      simp only [u, min_eq_left h', max_eq_right h']
    by_cases n : i = j
    · subst n; rw [aux_eq_lem_11803, of_apply, if_pos rfl, this]; ring
    · rw [aux_eq_lem_6886 _ n]
      simp only [of_apply, n, Ne.symm n, if_false, if_true, aux_sym_4960 i j, this]; ring
theorem aux_lem_8427 {S : AuxNs4330 r ℚ} (h : S.IsSymm) (e : aux_sym_8218 S = 0) : S = 0 := by
  have z : ∀ o, aux_sym_78 (S.map Rat.cast) o = 0 := fun o => by simp [aux_eq_lem_6847, e]
  have d : ∀ i, S i i = 0 := fun i => by simpa [aux_eq_lem_11803] using z (some ⟨(i, i), le_rfl⟩)
  have o : ∀ i j, i < j → S i j = 0 := fun i j a => by
    simpa [aux_eq_lem_6886 _ a.ne, d, h.apply i j] using z (some ⟨(i, j), a.le⟩)
  ext i j
  rcases lt_trichotomy i j with a | rfl | a
  exacts [o i j a, d i, (h.apply j i).trans (o j i a)]
def aux_decl_439 (β : aux_sym_3063 g r M →₀ ℕ) : aux_sym_3628 r →ₗ[ℂ] ℂ where
  toFun S := wt (aux_sym_78 S) β
  map_add' S S' := by simp only [sum_eq_lem_514, aux_eq_lem_11489, mul_add, Finset.sum_add_distrib]
  map_smul' a S := by simp only [sum_eq_lem_514, eq_of_complex_lem_476, Finset.mul_sum, mul_left_comm, smul_eq_mul, RingHom.id_apply]
theorem aux_sym_2471 (β : aux_sym_3063 g r M →₀ ℕ) (S : AuxNs4330 r ℚ) : aux_decl_439 β (S.map Rat.cast) = (wt (aux_sym_8218 S) β / 2 : ℚ) := by
  change wt _ _ = _
  simp only [sum_eq_lem_514, aux_eq_lem_6847, Finset.sum_div, mul_div_assoc]
  push_cast; rfl
theorem eq_of_complex_lem_344 {𝔲 : Sub r} {β β' : aux_sym_3063 g r M →₀ ℕ} (h : sumDef_207 𝔲 β β') {S : aux_sym_3628 r} (m : S ∈ aux_sym_9204 ℂ 𝔲) : aux_decl_439 β S = aux_decl_439 β' S :=
  LinearMap.eqOn_span (by rintro _ ⟨A, a, rfl⟩; rw [aux_sym_2471, aux_sym_2471, aux_sym_7912.1 h _ (.inr ⟨A, a, rfl⟩)]) m
theorem complex_eq_of_submodule_lem {𝔲 : Sub r} {w : aux_sym_6554 r → ℂ} (h : w ∈ Submodule.span ℂ ((fun (v : aux_sym_6554 r → ℚ) o => (v o : ℂ)) '' aux_sym_4202 𝔲)) :
    ∃ a, ∃ S ∈ aux_sym_9204 ℂ 𝔲, ∀ o, w o = a + aux_sym_78 S o := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨_, rfl | ⟨A, a, rfl⟩, rfl⟩ := hx
    · exact ⟨1, 0, zero_mem _, fun o => by simp [aux_sym_78]⟩
    · exact ⟨0, (2 : ℂ) • A.map Rat.cast, Submodule.smul_mem _ _ (Submodule.subset_span ⟨A, a, rfl⟩), fun o => by
        rw [eq_of_complex_lem_476, aux_eq_lem_6847]; ring⟩
  | zero => exact ⟨0, 0, zero_mem _, fun o => by simp [aux_sym_78]⟩
  | add x y _ _ a b =>
    obtain ⟨a, S, m, e⟩ := a
    obtain ⟨a', S', m', e'⟩ := b
    exact ⟨a + a', _, add_mem m m', fun o => by rw [Pi.add_apply, e, e', aux_eq_lem_11489]; ring⟩
  | smul t x _ a =>
    obtain ⟨a, S, m, e⟩ := a
    exact ⟨t * a, _, Submodule.smul_mem _ t m, fun o => by rw [Pi.smul_apply, e, eq_of_complex_lem_476, smul_eq_mul]; ring⟩
theorem aux_eq_lem_8435 (l : aux_sym_3875) (aux_sym_8407 : aux_sym_10729) {T : aux_sym_3628 (g + r)} (h : T ∈ aux_sym_10858 g r) {S : aux_sym_3628 r} (hS : S.IsSymm)
    (β : aux_sym_3063 g r M →₀ ℕ) : aux_sym_1403 (co M (T + aux_sym_161 g S)) β = ex (aux_decl_439 β S) * aux_sym_1403 (co M T) β := by
  rw [funext ((aux_eq_lem_15581 l aux_sym_8407 h hS).2 M), eq_of_complex_lem_632, eq_of_complex_lem_447 (aux_sym_78 S)]; rfl
theorem aux_lem_8873 (l : aux_sym_3875) {𝔲 : Sub r} (h : ∀ S ∈ 𝔲, S.IsSymm) {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) :
    aux_sym_179 (aux_decl_215 g 𝔲) T = {T' | ∃ S ∈ aux_sym_9204 ℂ 𝔲, T' = T + aux_sym_161 g S} := (((l.fld_1691 g r).2.2 T hT).2.2.2.2.2 𝔲 h).2.2.2
theorem aux_sym_10162 {𝔲 : Sub r} {x : aux_sym_3063 g r M → ℂ} {n : ℕ} {α : Fin n → aux_sym_3063 g r M →₀ ℕ}
    (h : ∀ s : Finset (aux_sym_3063 g r M →₀ ℕ), (∀ β ∈ s, ∀ β' ∈ s, sumDef_207 𝔲 β β') → ∃ (γ : aux_sym_3063 g r M →₀ ℕ) (e : ℕ),
      (∀ k ∈ γ.support, x k ≠ 0) ∧ ∀ β ∈ s, ∃ j : Fin e → Fin n, β + γ = ∑ i, α (j i)) {β β' : aux_sym_3063 g r M →₀ ℕ}
    (k : sumDef_207 𝔲 β β') : ∃ (γ : aux_sym_3063 g r M →₀ ℕ) (e : ℕ) (j j' : Fin e → Fin n), aux_sym_1403 x γ ≠ 0 ∧ ∀ y,
      aux_sym_1403 y β * aux_sym_1403 y γ = ∏ i, aux_sym_176 α y (j i) ∧ aux_sym_1403 y β' * aux_sym_1403 y γ = ∏ i, aux_sym_176 α y (j' i) := by
  classical
  obtain ⟨γ, e, a, b⟩ := h {β, β'} (by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro _ (rfl | rfl) _ (rfl | rfl)
    exacts [aux_lem_28150 rfl, k, aux_sym_7912.2 fun v h => (aux_sym_7912.1 k v h).symm, aux_lem_28150 rfl])
  obtain ⟨j, hj⟩ := b β (by simp)
  obtain ⟨j', hj'⟩ := b β' (by simp)
  exact ⟨γ, e, j, j', aux_iff_lem_1413.2 a, fun y => ⟨by rw [← aux_eq_lem_2507, hj, sum_prod_eq_of_finset_lem_2]; rfl, by rw [← aux_eq_lem_2507, hj', sum_prod_eq_of_finset_lem_2]; rfl⟩⟩

end aux_sym_2832.C
