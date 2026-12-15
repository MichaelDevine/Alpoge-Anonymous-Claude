import Mathlib

noncomputable section

open Submodule Set MvPolynomial

namespace ProjectiveVarieties.K.MatrixLinearNs2134

variable {k E : Type} [Field k] [Field E] [Algebra k E] {r : ℕ}

def polynomial_rings_le_of_nat_deg_lem (η : Fin r → Derivation k E E) (w : List (Fin r)) (a : E) : E := w.foldr (fun i f => η i f) a

def mvpolyPolyDef_12 (η : Fin r → Derivation k E E) (L : ℕ) : Submodule E (E → E) := span E (polynomial_rings_le_of_nat_deg_lem η '' {w | w.length < L})

theorem mono_le_lem_8 (η : Fin r → Derivation k E E) (L : ℕ) : mvpolyPolyDef_12 η L ≤ mvpolyPolyDef_12 η (L + 1) :=
  span_mono (image_mono fun _ h => Nat.lt_succ_of_lt h)

theorem matrix_linear_mem_lem_1582 (η : Fin r → Derivation k E E) (L : ℕ) (i : Fin r) (T : E → E) (h : T ∈ mvpolyPolyDef_12 η L) :
    (fun a => η i (T a)) ∈ mvpolyPolyDef_12 η (L + 1) := by
  induction h using span_induction with
  | mem T h =>
    obtain ⟨w, hw, rfl⟩ := h
    exact subset_span ⟨i :: w, Nat.succ_lt_succ hw, rfl⟩
  | zero =>
    have : (fun a => η i ((0 : E → E) a)) = 0 := by funext a; simp
    rw [this]; exact zero_mem _
  | add S T _ _ hS hT =>
    have : (fun a => η i ((S + T) a)) = (fun a => η i (S a)) + fun a => η i (T a) := by funext a; simp
    rw [this]; exact add_mem hS hT
  | smul c T h hT =>
    have : (fun a => η i ((c • T) a)) = c • (fun a => η i (T a)) + η i c • T := by
      funext a; simp [mul_comm]
    rw [this]; exact add_mem (smul_mem _ _ hT) (smul_mem _ _ (mono_le_lem_8 η L h))

theorem combinatoricsGraphDef_24 (η : Fin r → Derivation k E E)
    (polynomial_rings_eq_lem_148 : ∀ i j, ∃ b : Fin r → E, ∀ a, η i (η j a) - η j (η i a) = ∑ l, b l * η l a) {w w' : List (Fin r)}
    (h : w.Perm w') : polynomial_rings_le_of_nat_deg_lem η w - polynomial_rings_le_of_nat_deg_lem η w' ∈ mvpolyPolyDef_12 η w.length := by
  induction h with
  | nil => simp
  | @cons i w w' _ ih =>
    have : polynomial_rings_le_of_nat_deg_lem η (i :: w) - polynomial_rings_le_of_nat_deg_lem η (i :: w') = fun a => η i ((polynomial_rings_le_of_nat_deg_lem η w - polynomial_rings_le_of_nat_deg_lem η w') a) := by
      funext a; simp [polynomial_rings_le_of_nat_deg_lem]
    rw [this]; exact matrix_linear_mem_lem_1582 η _ i _ ih
  | swap i j w =>
    obtain ⟨b, hb⟩ := polynomial_rings_eq_lem_148 j i
    have : polynomial_rings_le_of_nat_deg_lem η (j :: i :: w) - polynomial_rings_le_of_nat_deg_lem η (i :: j :: w) = ∑ l, b l • polynomial_rings_le_of_nat_deg_lem η (l :: w) := by
      funext a
      have := hb (polynomial_rings_le_of_nat_deg_lem η w a)
      simpa [polynomial_rings_le_of_nat_deg_lem, Finset.sum_apply] using this
    rw [this]
    exact sum_mem fun l _ => smul_mem _ _ (subset_span ⟨l :: w, by simp, rfl⟩)
  | trans h1 _ ih1 ih2 =>
    have := add_mem ih1 (h1.length_eq ▸ ih2)
    simpa using this

theorem abelian_heights_eq_lem_8 (r L : ℕ) : ∃ rep : (Fin r → Fin (L + 1)) → List (Fin r), (∀ e, (rep e).length ≤ L) ∧
    ∀ w : List (Fin r), w.length ≤ L → ∃ e, w.Perm (rep e) := by
  classical
  have : ∀ e : Fin r → Fin (L + 1), ∃ w : List (Fin r), w.length ≤ L ∧
      ∀ w' : List (Fin r), w'.length ≤ L → (∀ i, w'.count i = e i) → w'.Perm w := fun e => by
    by_cases h : ∃ w : List (Fin r), w.length ≤ L ∧ ∀ i, w.count i = e i
    · obtain ⟨w, h1, h2⟩ := h
      exact ⟨w, h1, fun w' _ h => List.perm_iff_count.2 fun i => (h i).trans (h2 i).symm⟩
    · exact ⟨[], Nat.zero_le _, fun w' h1 h2 => (h ⟨w', h1, h2⟩).elim⟩
  choose rep h1 h2 using this
  exact ⟨rep, h1, fun w hw => ⟨fun i => ⟨w.count i, Nat.lt_succ_of_le (List.count_le_length.trans hw)⟩,
    h2 _ w hw fun _ => rfl⟩⟩

theorem sum_eq_zero_lem_20 (η : Fin r → Derivation k E E)
    (polynomial_rings_eq_lem_148 : ∀ i j, ∃ b : Fin r → E, ∀ a, η i (η j a) - η j (η i a) = ∑ l, b l * η l a) {J : Type} [Fintype J]
    (a b : J → E) (L : ℕ) (h : ∀ w : List (Fin r), w.length ≤ L → ∃ w', w.Perm w' ∧ ∑ j, a j * polynomial_rings_le_of_nat_deg_lem η w' (b j) = 0) :
    ∀ w : List (Fin r), w.length ≤ L → ∑ j, a j * polynomial_rings_le_of_nat_deg_lem η w (b j) = 0 := by
  let φ : (E → E) →ₗ[E] E := ∑ j, a j • LinearMap.proj (b j)
  have hφ : ∀ T, φ T = ∑ j, a j * T (b j) := fun T => by simp [φ, LinearMap.sum_apply]
  have : ∀ m, ∀ w : List (Fin r), w.length = m → w.length ≤ L → φ (polynomial_rings_le_of_nat_deg_lem η w) = 0 := fun m => by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro w hm hw
      obtain ⟨w', hp, h0⟩ := h w hw
      have h1 : mvpolyPolyDef_12 η w.length ≤ LinearMap.ker φ := span_le.2 (by
        rintro _ ⟨v, core_arithmetic_eq_lem_15176, rfl⟩
        exact ih v.length (hm ▸ core_arithmetic_eq_lem_15176) v rfl ((le_of_lt core_arithmetic_eq_lem_15176).trans hw))
      have h2 := h1 (combinatoricsGraphDef_24 η polynomial_rings_eq_lem_148 hp)
      rw [LinearMap.mem_ker, map_sub, hφ (polynomial_rings_le_of_nat_deg_lem η w'), h0, sub_zero] at h2
      exact h2
  intro w hw
  rw [← hφ]; exact this _ w rfl hw

theorem submodule_abs_le_lem_32 {W : Submodule k E} (h : (1 : E) ∈ W) {m m' : ℕ} (hm : m ≤ m') : W ^ m ≤ W ^ m' := by
  induction hm with
  | refl => exact le_rfl
  | step _ ih =>
    intro a ha
    rw [pow_succ, ← mul_one a]
    exact mul_mem_mul (ih ha) h

theorem core_arithmetic_eq_lem_826 {W : Submodule k E} {m m' : ℕ} {a b : E} (ha : a ∈ W ^ m) (hb : b ∈ W ^ m') : a * b ∈ W ^ (m + m') := by
  rw [pow_add]; exact mul_mem_mul ha hb

theorem prod_mem_of_submodule_lem_4 {W : Submodule k E} (h : (1 : E) ∈ W) {n M : ℕ} (y : Fin n → E) (hy : ∀ i, y i ∈ W)
    (e : Fin n → Fin (M + 1)) : ∏ i, y i ^ (e i : ℕ) ∈ W ^ (n * M) := by
  have : ∀ s : Finset (Fin n), ∏ i ∈ s, y i ^ (e i : ℕ) ∈ W ^ (s.card * M) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp [Submodule.one_le.1 le_rfl]
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul, add_comm]
      exact core_arithmetic_eq_lem_826 (submodule_abs_le_lem_32 h (Nat.le_of_lt_succ (e i).2) (pow_mem_pow W (hy i) _)) ih
  simpa using this Finset.univ

theorem matrix_linear_mem_of_submodule_lem_236 {W : Submodule k E} (h : (1 : E) ∈ W) {c : ℕ} (D : Derivation k E E) (hD : ∀ a ∈ W, D a ∈ W ^ c) (m : ℕ) :
    ∀ a ∈ W ^ m, D a ∈ W ^ (m + c) := by
  induction m with
  | zero =>
    intro a ha
    rw [pow_zero, Submodule.mem_one] at ha
    obtain ⟨y, rfl⟩ := ha
    simp
  | succ m ih =>
    intro a ha
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha (fun x hx y hy => ?_) fun x y hx hy => by rw [map_add]; exact add_mem hx hy
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    refine add_mem (submodule_abs_le_lem_32 h (by omega) (core_arithmetic_eq_lem_826 hx (hD y hy))) (submodule_abs_le_lem_32 h (by omega) (core_arithmetic_eq_lem_826 (m := 1) ?_ (ih x hx)))
    rwa [pow_one]

theorem matrix_linear_mem_of_submodule_lem_156 {W : Submodule k E} (h : (1 : E) ∈ W) {c : ℕ} (η : Fin r → Derivation k E E)
    (hD : ∀ i, ∀ a ∈ W, η i a ∈ W ^ c) (m : ℕ) (a : E) (ha : a ∈ W ^ m) (w : List (Fin r)) :
    polynomial_rings_le_of_nat_deg_lem η w a ∈ W ^ (m + c * w.length) := by
  induction w with
  | nil => simpa [polynomial_rings_le_of_nat_deg_lem] using ha
  | cons i w ih =>
    rw [List.length_cons, Nat.mul_succ, ← add_assoc]
    exact matrix_linear_mem_of_submodule_lem_236 h (η i) (hD i) _ _ ih

theorem matrix_linear_exists_of_submodule_lem_18 {W : Submodule k E} (h : (1 : E) ∈ W) {s : Set E} (hs : s ⊆ W) {a : E} (ha : a ∈ Algebra.adjoin k s) :
    ∃ c, a ∈ W ^ c := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact ⟨1, by rw [pow_one]; exact hs hx⟩
  | algebraMap y => exact ⟨0, by rw [pow_zero]; exact algebraMap_mem y⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨d, hd⟩ := hy
    exact ⟨c + d, add_mem (submodule_abs_le_lem_32 h (by omega) hc) (submodule_abs_le_lem_32 h (by omega) hd)⟩
  | mul x y _ _ hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨d, hd⟩ := hy
    exact ⟨c + d, core_arithmetic_eq_lem_826 hc hd⟩

theorem prime_val_lt_lem_2 {n : ℕ} (z : Fin n → E) (η : Fin r → Derivation k E E) (A : Subalgebra k E) (hA : A.FG)
    (hz : ∀ i, z i ∈ A) (hη : ∀ i, ∀ a ∈ A, η i a ∈ A) : ∃ (l c : ℕ) (x : Fin l → E),
    (∀ i, z i ∈ span k (range (Fin.cons 1 x : Fin (l + 1) → E)) ^ c) ∧
      ∀ i, ∀ a ∈ span k (range (Fin.cons 1 x : Fin (l + 1) → E)),
        η i a ∈ span k (range (Fin.cons 1 x : Fin (l + 1) → E)) ^ c := by
  obtain ⟨s, rfl⟩ := hA
  let x : Fin s.card → E := fun i => s.equivFin.symm i
  let W := span k (range (Fin.cons 1 x : Fin (s.card + 1) → E))
  have h1 : (1 : E) ∈ W := subset_span ⟨0, rfl⟩
  have hs : (s : Set E) ⊆ W := fun a ha => subset_span ⟨(s.equivFin ⟨a, ha⟩).succ, by simp [x]⟩
  choose c hc using fun i => matrix_linear_exists_of_submodule_lem_18 h1 hs (hz i)
  choose d hd using fun (p : Fin r × Fin s.card) =>
    matrix_linear_exists_of_submodule_lem_18 h1 hs (hη p.1 (x p.2) (Algebra.subset_adjoin (s.equivFin.symm p.2).2))
  refine ⟨s.card, ∑ i, c i + ∑ p, d p, x, fun i => submodule_abs_le_lem_32 h1 ?_ (hc i), fun i a ha => ?_⟩
  · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_add_right _ _)
  · induction ha using span_induction with
    | mem a ha =>
      obtain ⟨j, rfl⟩ := ha
      refine Fin.cases ?_ (fun j => ?_) j
      · simp
      · exact submodule_abs_le_lem_32 h1 ((Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (i, j))).trans
          (Nat.le_add_left _ _)) (hd (i, j))
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul t a _ ha => rw [Derivation.map_smul]; exact smul_mem _ _ ha

def ex {n M : ℕ} (e : Fin n → Fin (M + 1)) : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => e i

theorem mvpoly_poly_coeff_eq_lem_104 {R : Type} [CommRing R] {n M : ℕ} (g : (Fin n → Fin (M + 1)) → R) (e : Fin n → Fin (M + 1)) :
    (∑ e', monomial (ex e') (g e') : MvPolynomial (Fin n) R).coeff (ex e) = g e := by
  classical
  rw [coeff_sum, Finset.sum_eq_single e]
  · simp
  · intro e' _ h
    rw [coeff_monomial, ite_eq_right]
    intro h'
    exact h (funext fun i => Fin.ext (by simpa [ex] using DFunLike.congr_fun h' i))
  · simp

theorem supp_coeff_sum_mem_lem_26 {n M : ℕ} (g : (Fin n → Fin (M + 1)) → E) (F : (Fin n →₀ ℕ) → E) (P : MvPolynomial (Fin n) E)
    (hP : P = ∑ e', monomial (ex e') (g e')) : ∑ α : P.support, P.coeff α * F α = ∑ e, g e * F (ex e) := by
  let ψ : MvPolynomial (Fin n) E →ₗ[E] E := (basisMonomials (Fin n) E).constr E F
  have hψ : ∀ α c, ψ (monomial α c) = c * F α := fun α c => by
    have : (monomial α c : MvPolynomial (Fin n) E) = c • basisMonomials (Fin n) E α := by
      simp [smul_monomial]
    rw [this, map_smul, Module.Basis.constr_basis, smul_eq_mul]
  have h1 : ψ P = ∑ α : P.support, P.coeff α * F α := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum, Finset.sum_coe_sort P.support fun α => P.coeff α * F α]
    exact Finset.sum_congr rfl fun α _ => hψ _ _
  rw [← h1, hP, map_sum]
  exact Finset.sum_congr rfl fun α _ => hψ _ _

theorem abelian_heights_le_lem_14 (n r C c H : ℕ) : ∃ M, (C * ((n + (r + 1)) * M) + 1) ^ r *
    (H * (c * ((n + (r + 1)) * M) + (c * ((n + (r + 1)) * M) + c * (C * ((n + (r + 1)) * M))) + 1) ^ n) <
      (M + 1) ^ (r + 1) * (M + 1) ^ n := by
  set s := n + (r + 1)
  set B := C * s + 1
  set B' := c * s + (c * s + c * (C * s)) + 1
  refine ⟨B ^ r * H * B' ^ n, ?_⟩
  set M := B ^ r * H * B' ^ n with hM
  have h1 : C * (s * M) + 1 ≤ B * (M + 1) := by simp only [B]; nlinarith [Nat.zero_le (C * s), Nat.zero_le M]
  have h2 : c * (s * M) + (c * (s * M) + c * (C * (s * M))) + 1 ≤ B' * (M + 1) := by
    simp only [B']; nlinarith [Nat.zero_le (c * s), Nat.zero_le M, Nat.zero_le (c * (C * s))]
  calc _ ≤ (B * (M + 1)) ^ r * (H * (B' * (M + 1)) ^ n) := by gcongr
    _ = M * ((M + 1) ^ r * (M + 1) ^ n) := by rw [mul_pow, mul_pow]; conv_rhs => rw [hM]; rw [← hM]; 
                                              nth_rewrite 3 [hM]; ring
    _ < (M + 1) * ((M + 1) ^ r * (M + 1) ^ n) := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self M) (by positivity)
    _ = _ := by ring

theorem matrix_linear_prop_of_matrix_lem {n : ℕ} (z : Fin n → E) (hz : AlgebraicIndependent k z) (η : Fin r → Derivation k E E)
    (polynomial_rings_eq_lem_148 : ∀ i j, ∃ b : Fin r → E, ∀ a, η i (η j a) - η j (η i a) = ∑ l, b l * η l a) (V W : Submodule k E)
    (hV : (1 : E) ∈ V) (hzV : ∀ i, z i ∈ V) (u : Fin (r + 1) → E) (hu : ∀ i, u i ∈ V) (hW : (1 : E) ∈ W) (hfg : W.FG)
    (c H C : ℕ) (hVW : V ≤ W ^ c) (hη : ∀ i, ∀ a ∈ W, η i a ∈ W ^ c)
    (hH : ∀ N, Module.finrank k ↥(W ^ N) ≤ H * (N + 1) ^ n)
    (matrix_eq_zero_lem_168 : ∀ (N : ℕ) (J : Type) [Fintype J] (a b : J → E), (∀ j, a j ∈ V ^ N ∧ b j ∈ V ^ N) →
      (∀ w : List (Fin r), w.length ≤ C * N → ∑ j, a j * polynomial_rings_le_of_nat_deg_lem η w (b j) = 0) → ∀ w, ∑ j, a j * polynomial_rings_le_of_nat_deg_lem η w (b j) = 0) :
    ∃ P : MvPolynomial (Fin (r + 1)) E, P ≠ 0 ∧ ∀ w, ∑ α : P.support, P.coeff α * polynomial_rings_le_of_nat_deg_lem η w (∏ i, u i ^ α.1 i) = 0 := by
  classical
  obtain ⟨M, hM⟩ := abelian_heights_le_lem_14 n r C c H
  set N := (n + (r + 1)) * M with hN
  obtain ⟨rep, hr1, norm_le_lem_480⟩ := abelian_heights_eq_lem_8 r (C * N)
  have h_le_hyp_13008 : ∀ β : Fin n → Fin (M + 1), ∏ i, z i ^ (β i : ℕ) ∈ V ^ N := fun β =>
    submodule_abs_le_lem_32 hV (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) (prod_mem_of_submodule_lem_4 hV z hzV β)
  have h_step_hyp_32366 : ∀ α : Fin (r + 1) → Fin (M + 1), ∏ i, u i ^ (α i : ℕ) ∈ V ^ N := fun α =>
    submodule_abs_le_lem_32 hV (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)) (prod_mem_of_submodule_lem_4 hV u hu α)
  have mvpoly_poly_ideal_exists_lem_42 : V ^ N ≤ W ^ (c * N) := (pow_le_pow_left' hVW N).trans_eq (pow_mul W c N).symm
  let K := c * N + (c * N + c * (C * N))
  let v : (Fin (r + 1) → Fin (M + 1)) × (Fin n → Fin (M + 1)) → (Fin r → Fin (C * N + 1)) → ↥(W ^ K) := fun p e =>
    ⟨(∏ i, z i ^ (p.2 i : ℕ)) * polynomial_rings_le_of_nat_deg_lem η (rep e) (∏ i, u i ^ (p.1 i : ℕ)), core_arithmetic_eq_lem_826 (mvpoly_poly_ideal_exists_lem_42 (h_le_hyp_13008 p.2))
      (submodule_abs_le_lem_32 hW (Nat.add_le_add_left (Nat.mul_le_mul_left _ (hr1 e)) _) (matrix_linear_mem_of_submodule_lem_156 hW η hη _ _ (mvpoly_poly_ideal_exists_lem_42 (h_step_hyp_32366 p.1)) (rep e)))⟩
  have : Module.Finite k ↥(W ^ K) := Module.Finite.iff_fg.2 (hfg.pow K)
  have core_arithmetic_eq_lem_15176 : ¬ LinearIndependent k v := fun h => by
    have h1 := h.fintype_card_le_finrank
    rw [Module.finrank_pi_fintype, Finset.sum_const, smul_eq_mul] at h1
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Finset.card_univ] at h1
    exact absurd (h1.trans (Nat.mul_le_mul_left _ (hH K))) (not_le.2 hM)
  obtain ⟨g, hg, ⟨α₀, β₀⟩, coeff_ne_zero_of_val_lem⟩ := Fintype.not_linearIndependent_iff.1 core_arithmetic_eq_lem_15176
  let a : (Fin (r + 1) → Fin (M + 1)) → E := fun α => ∑ β, g (α, β) • ∏ i, z i ^ (β i : ℕ)
  have ha : a α₀ ≠ 0 := fun h => coeff_ne_zero_of_val_lem (by
    have h1 : aeval z (∑ β, monomial (ex β) (g (α₀, β)) : MvPolynomial (Fin n) k) = 0 := by
      rw [← h, map_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Algebra.smul_def]
      simp [ex]
    have h2 := mvpoly_poly_coeff_eq_lem_104 (fun β => g (α₀, β)) β₀
    rw [algebraicIndependent_iff.1 hz _ h1] at h2
    simpa using h2.symm)
  refine ⟨∑ α, monomial (ex α) (a α), fun h => ha ?_, fun w => ?_⟩
  · have h2 := mvpoly_poly_coeff_eq_lem_104 a α₀
    rw [h] at h2
    simpa using h2.symm
  · rw [supp_coeff_sum_mem_lem_26 a (fun γ => polynomial_rings_le_of_nat_deg_lem η w (∏ i, u i ^ γ i)) _ rfl]
    refine matrix_eq_zero_lem_168 N _ a (fun α => ∏ i, u i ^ (α i : ℕ)) (fun α => ⟨sum_mem fun β _ => smul_mem _ _ (h_le_hyp_13008 β), h_step_hyp_32366 α⟩)
      (sum_eq_zero_lem_20 η polynomial_rings_eq_lem_148 _ _ _ fun w hw => ?_) w
    obtain ⟨e, he⟩ := norm_le_lem_480 w hw
    refine ⟨_, he, ?_⟩
    have h1 := congrArg Subtype.val (congrFun hg e)
    simp only [Finset.sum_apply, Pi.smul_apply, Submodule.coe_sum, Submodule.coe_smul, v, Fintype.sum_prod_type,
      Pi.zero_apply, ZeroMemClass.coe_zero] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [a, Finset.sum_mul, smul_mul_assoc]

end ProjectiveVarieties.K.MatrixLinearNs2134
