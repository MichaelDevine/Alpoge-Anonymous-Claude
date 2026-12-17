import Proofs.Matrix.MatrixDetLinearMap29
import Proofs.Matrix.MatrixTraceLinearMapEq4
import Proofs.Matrix.MatrixDetLinearMap24
import Proofs.General.AuxDefs62

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.AuxNs31.aux_sym_6599
open Matrix Complex aux_sym_6671 aux_sym_6671.aux_sym_2902 aux_sym_6671.aux_sym_2902.AuxNs2056
open aux_sym_6671.L (aux_sym_7426 aux_eq_lem_4990 aux_eq_lem_10532)
open aux_sym_9078 (AuxNs196 aux_sym_3628 aux_sym_6975 aux_sym_5458 aux_sym_2941 aux_sym_345 toR)
open aux_sym_9078.aux_sym_918 (aux_sym_2869 aux_eq_lem_9282)
open aux_sym_2832 (aux_sym_241 aux_sym_6869 aux_sym_175 aux_sym_7739 aux_sym_7858 aux_sym_8656 AuxNs4330 auxDef_2505 auxDef_11792 auxDef_12460 auxDef_11251 low AuxNs3229 aux_sym_237 aux_sym_8626 aux_sym_10858 toC)
variable {n g r : ℕ}

def aux_sym_10136 {ι κ : Type} (A : Matrix ι κ ℚ) : Prop := ∀ i j, A i j ∈ (Int.castRingHom ℚ).range
section
variable {ι κ κ' : Type} {A : Matrix ι κ ℚ} {B : Matrix κ κ' ℚ} {c : ℚ}
theorem aux_sym_10136.mul [Fintype κ] (a : aux_sym_10136 A) (b : aux_sym_10136 B) : aux_sym_10136 (A * B) := fun i j => Subring.sum_mem _ fun k _ => mul_mem (a i k) (b k j)
theorem aux_sym_10136.smul (a : aux_sym_10136 A) (h : c ∈ (Int.castRingHom ℚ).range) : aux_sym_10136 (c • A) := fun i j => mul_mem h (a i j)
theorem aux_sym_10136.aux_sym_191 (a : aux_sym_10136 A) : aux_sym_10136 (-A) := fun i j => neg_mem (a i j)
theorem aux_sym_10136.aux_sym_79 (a : aux_sym_10136 A) : aux_sym_10136 Aᵀ := fun i j => a j i
theorem aux_decl_63 : aux_sym_10136 (0 : Matrix ι κ ℚ) := fun _ _ => zero_mem _
theorem aux_sym_7014 [DecidableEq ι] : aux_sym_10136 (1 : Matrix ι ι ℚ) := fun i j => by
  rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
end
theorem aux_iff_lem_2074 {A : AuxNs196 g ℚ} : aux_sym_10136 A ↔ ∃ B, A = aux_sym_345 B := ⟨fun h => by
  choose B e using fun i j => RingHom.mem_range.1 (h i j)
  exact ⟨of B, Matrix.ext fun i j => (e i j).symm⟩, fun ⟨B, e⟩ i j => ⟨B i j, by rw [e]; rfl⟩⟩
theorem aux_sym_1988 (K : Type) [Field K] : (J (Fin g) ℤ).map (Int.castRingHom K) = J (Fin g) K := by
  ext (i | i) (j | j) <;> simp [J, one_apply]
theorem aux_sym_8928 : aux_sym_10136 (J (Fin g) ℚ) := aux_iff_lem_2074.2 ⟨_, (aux_sym_1988 ℚ).symm⟩
theorem aux_lem_14561 {a v v' S c d} (ha : aux_sym_10136 a) (aux_sym_6589 : aux_sym_10136 v) (hv' : aux_sym_10136 v') (hS : aux_sym_10136 S) (hc : aux_sym_10136 c) (hd : aux_sym_10136 d) :
    aux_sym_10136 (aux_sym_7739 a v v' S c d : AuxNs196 (g + r) ℚ) := fun i j => by
  obtain ⟨i, rfl⟩ := (aux_sym_7858 g r).surjective i
  obtain ⟨j, rfl⟩ := (aux_sym_7858 g r).surjective j
  simp only [aux_sym_7739, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rcases i with i | i | i <;> rcases j with j | j | j
  exacts [ha _ _, zero_mem _, aux_sym_6589 _ _, hv' _ _, hc _ _, hS _ _, zero_mem _, zero_mem _, hd _ _]
theorem aux_decl_944 {c : ℚ} {v : aux_sym_8656 g r ℚ} (h : c ∈ (Int.castRingHom ℚ).range) (aux_sym_6589 : aux_sym_10136 v) : aux_sym_10136 (aux_sym_241 c 0 v 0) :=
  aux_lem_14561 aux_decl_63 aux_sym_6589 (aux_sym_6589.aux_sym_79.mul aux_sym_8928).aux_sym_191 aux_decl_63 (aux_sym_7014.smul (neg_mem h)) (aux_sym_7014.smul h)
section
variable (K : Type) [Field K] [CharZero K]
theorem aux_iff_lem_117 {β : aux_sym_5458 (g + r)} : AuxNs3229 β ↔ ∀ j, β.1.map (Int.cast : ℤ → K) *ᵥ low K g j = low K g j :=
  forall_congr' fun j => by
    simp only [low, mulVec_single_one, funext_iff, col_apply, map_apply, Pi.single_apply]
    refine forall_congr' fun i => ?_
    split_ifs <;> norm_cast
theorem aux_lem_21184 {B : AuxNs196 g ℤ} : B ∈ symplecticGroup (Fin g) ℤ ↔ B.map (Int.cast : ℤ → K) ∈ symplecticGroup (Fin g) K := by
  rw [SymplecticGroup.mem_iff', SymplecticGroup.mem_iff', ← aux_sym_1988 K, ← (Matrix.map_injective (f := Int.castRingHom K) Int.cast_injective).eq_iff]
  simp only [Matrix.map_mul]
  rfl
end

theorem conj (l1 : aux_sym_9078.AuxNs382) (aux_sym_1247 : aux_sym_9078.AuxNs459) (M : auxDef_11792) (M2 : auxDef_12460) (aux_sym_9823 : auxDef_11251) {φ : AuxNs196 (g + r) ℚ →ₗ[ℚ] AuxNs196 (g + r) ℚ} (h : aux_sym_10576 φ)
    (i0 : ∀ A, auxDef_2505 A → φ A = 0 → A = 0) (aux_sym_2279 : ∀ A, auxDef_2505 A → aux_sym_10136 A → aux_sym_10136 (φ A)) (aux_sym_2416 : ∃ B, aux_sym_10136 B ∧ φ (aux_sym_237 g r) = aux_sym_237 g r + (2 : ℚ) • B)
    (aux_sym_3558 : ∀ T ∈ aux_sym_10858 g r, ∀ A, auxDef_2505 A → aux_sym_2832.aux_sym_8744 T = toC A → ∃ T' ∈ aux_sym_10858 g r, aux_sym_2832.aux_sym_8744 T' = toC (φ A)) :
    ∃ β : aux_sym_5458 (g + r), AuxNs3229 β ∧ ∀ A, auxDef_2505 A → φ A * aux_sym_345 β.1 = aux_sym_345 β.1 * A := by
  rcases r with _ | r
  · have aux_sym_6129 : ∀ A : AuxNs196 (g + 0) ℚ, aux_sym_2941 A → auxDef_2505 A := fun A a => ⟨a, 0, fun j => j.elim0⟩
    have pu : ∀ A : AuxNs196 (g + 0) ℂ, aux_sym_8626 A = A := fun A => by ext (i | i) (j | j) <;> rfl
    have gc : ∀ T ∈ aux_sym_10858 g 0, aux_sym_2832.aux_sym_8744 T = aux_sym_2832.aux_sym_267 (aux_sym_9078.aux_sym_822 T) := fun T t => (pu _).symm.trans
      ((congrArg aux_sym_8626 (aux_sym_9823 g 0 T t).2.2.1).trans ((M g 0).1 ℂ _ 0 0 _ 0 _ 0 _ 0).2.2.1)
    have aux_sym_638 : ∀ A : AuxNs196 (g + 0) ℚ, aux_sym_2832.aux_sym_267 (toR A) = toC A := fun A => by ext; simp [aux_sym_2832.aux_sym_267, toR, toC]
    obtain ⟨β, e⟩ := AuxNs2056.aux_decl_300 l1 aux_sym_1247 φ (fun A a => (h.par A (aux_sym_6129 A a)).1) (fun A B a b => h.aux_sym_1028 A B (aux_sym_6129 A a) (aux_sym_6129 B b))
      (fun B b => (h.aux_sym_625 B (aux_sym_6129 B b)).imp fun A a => ⟨a.1.1, a.2⟩) (fun A a => i0 A (aux_sym_6129 A a)) (fun Y ⟨y, τ, t, e⟩ => by
        obtain ⟨T, t', e'⟩ := aux_sym_3558 τ ⟨t.1, t⟩ Y (aux_sym_6129 Y y) (by rw [gc τ ⟨t.1, t⟩, e, aux_sym_638])
        rw [gc T t', ← aux_sym_638] at e'
        exact ⟨(h.par Y (aux_sym_6129 Y y)).1, T, t'.2, Matrix.map_injective ofReal_injective e'⟩)
      fun A a => aux_iff_lem_2074.1 (aux_sym_2279 _ (aux_sym_6129 _ (aux_lem_22712 (Int.castRingHom ℚ) a)) (aux_iff_lem_2074.2 ⟨A, rfl⟩))
    exact ⟨β, fun j => j.elim0, fun A a => e A a.1⟩
  obtain ⟨γ, s, b, S, q, e, aux_sym_6589, H⟩ := aux_sym_7269 M 0 h M2
  obtain ⟨B, aux_sym_3952, eB⟩ := aux_sym_2416
  have h_step_15460 : aux_sym_10136 γ := fun i k => by
    have := congrFun₂ (aux_sym_6589 (single k 0 1)) i 0
    rw [mul_single_apply_same, mul_one] at this
    exact this ▸ aux_sym_2279 _ (P M 0 _ aux_decl_149 isSymm_zero) (aux_decl_944 (zero_mem _) fun i j => by
      rw [single_apply]; split_ifs; exacts [one_mem _, zero_mem _]) _ _
  obtain rfl : b = (2 : ℚ) • aux_sym_2167 B := by simpa [aux_sym_237, aux_eq_lem_13071] using congrArg aux_sym_2167 (e.symm.trans eB)
  obtain rfl : S = (2 : ℚ) • pS B := by simpa [aux_sym_237, aux_eq_lem_11589] using congrArg pS (e.symm.trans eB)
  have aux_sym_529 : aux_sym_10136 (aux_sym_2167 B) := fun _ _ => aux_sym_3952 _ _
  have aux_sym_10669 := aux_sym_529.smul (c := 2) ⟨2, rfl⟩
  obtain ⟨β, eβ⟩ := aux_iff_lem_2074.1 (show aux_sym_10136 (aux_sym_175 γ ((2 : ℚ) • aux_sym_2167 B) ((2 : ℚ)⁻¹ • (2 : ℚ) • pS B)) from
    aux_lem_14561 h_step_15460 aux_sym_10669 ((aux_sym_10669.aux_sym_79.mul aux_sym_8928).mul h_step_15460).aux_sym_191 (by
      rw [Matrix.mul_smul, inv_smul_smul₀ two_ne_zero, inv_smul_smul₀ two_ne_zero]
      exact fun i j => sub_mem (aux_sym_3952 _ _) ((aux_sym_10669.aux_sym_79.mul aux_sym_8928).mul aux_sym_529 i j)) aux_sym_7014 aux_sym_7014)
  obtain ⟨p1, p2⟩ := (((M2 g (r + 1)).1 ℚ).1 _).2 ⟨γ, s, _, _, q.smul _, eβ.symm⟩
  exact ⟨⟨β, (aux_lem_21184 ℚ).2 p1⟩, (aux_iff_lem_117 ℚ).2 p2, eβ ▸ H⟩

variable {𝔲 : aux_sym_2832.Sub r} {D : aux_sym_2482 n} {ρ : aux_sym_3583 n ℚ →ₗ[ℚ] AuxNs196 (g + r) ℚ} {β β' : aux_sym_5458 (g + r)} {a a' : aux_sym_5046 n ℤ}
section
variable (K : Type) [Field K] [CharZero K]
theorem aux_eq_lem_5313 (x : aux_sym_3583 n ℚ) : aux_sym_332 ρ K (aux_decl_221 K x) = (ρ x).map Rat.cast := by
  have : ρ x = ∑ i, x i • ρ (Pi.single i 1) := by
    conv_lhs => rw [pi_eq_sum_univ' x]
    simp only [map_sum, map_smul]
  rw [this]
  ext i j
  simp [aux_sym_332, Fintype.linearCombination_apply, Matrix.sum_apply, aux_decl_221]
theorem aux_eq_lem_3672 (a : aux_sym_5046 n ℤ) (x : aux_sym_3583 n ℚ) : aux_decl_221 K (a.map Int.cast *ᵥ x) = a.map Int.cast *ᵥ aux_decl_221 K x :=
  funext fun i => by simp [aux_decl_221, mulVec, dotProduct]
theorem aux_eq_lem_8921 (x y : aux_sym_3583 n ℚ) : aux_decl_221 K (ad D.L ℚ x *ᵥ y) = ad D.L K (aux_decl_221 K x) *ᵥ aux_decl_221 K y :=
  funext fun i => ((Rat.castHom K).map_mulVec _ y i).trans (by rw [S.aux_eq_lem_10227]; rfl)
theorem aux_decl_329 : Function.Injective (aux_decl_221 K : aux_sym_3583 n ℚ → _) := fun _ _ e => funext fun i => Rat.cast_injective (congrFun e i)
omit [CharZero K] in
theorem aux_decl_33 {f : aux_sym_3583 n K →ₗ[K] AuxNs196 g K} {a : aux_sym_5046 n K} {p : AuxNs196 g K} (h : ∀ i, f (a *ᵥ Pi.single i 1) * p = p * f (Pi.single i 1))
    (x : aux_sym_3583 n K) : f (a *ᵥ x) * p = p * f x := by
  rw [pi_eq_sum_univ' x]
  simp only [mulVec_sum, mulVec_smul, map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, h]
end
theorem aux_eq_lem_15569 (a : aux_sym_5046 n ℤ) (b : aux_sym_3583 n ℤ) : aux_sym_7755 (a *ᵥ b) = a.map Int.cast *ᵥ aux_sym_7755 b := funext fun i => by simp [aux_sym_7755, mulVec, dotProduct]
variable (ρ) in
def aux_sym_3505 (β : aux_sym_5458 (g + r)) (a : aux_sym_5046 n ℤ) : Prop := ∀ x, ρ (a.map Int.cast *ᵥ x) * aux_sym_345 β.1 = aux_sym_345 β.1 * ρ x
theorem aux_sym_3505.mul (h : aux_sym_3505 ρ β a) (h' : aux_sym_3505 ρ β' a') : aux_sym_3505 ρ (β * β') (a * a') := fun x => by
  rw [show (a * a').map (Int.cast : ℤ → ℚ) = a.map Int.cast * a'.map Int.cast from Matrix.map_mul (f := Int.castRingHom ℚ),
    ← mulVec_mulVec, show aux_sym_345 (β * β').1 = aux_sym_345 β.1 * aux_sym_345 β'.1 from aux_sym_2869 _ _, ← mul_assoc, h, mul_assoc, h', mul_assoc]
theorem aux_sym_1850 (β : aux_sym_5458 g) : aux_sym_345 β.1 * aux_sym_345 (β⁻¹).1 = 1 ∧ aux_sym_345 (β⁻¹).1 * aux_sym_345 β.1 = 1 :=
  ⟨(aux_sym_2869 _ _).symm.trans ((congrArg (aux_sym_345 ·.1) (mul_inv_cancel β)).trans aux_eq_lem_9282),
    (aux_sym_2869 _ _).symm.trans ((congrArg (aux_sym_345 ·.1) (inv_mul_cancel β)).trans aux_eq_lem_9282)⟩
theorem aux_sym_3505.aux_decl_130 {γ : aux_sym_5527 n} (h : aux_sym_3505 ρ β γ.1) : aux_sym_3505 ρ β⁻¹ (γ⁻¹).1 := fun x => by
  have := h (aux_sym_7426 ℚ γ⁻¹ *ᵥ x)
  rw [mulVec_mulVec, (aux_eq_lem_10532 γ).1, one_mulVec] at this
  rw [← one_mul (ρ _ * _), ← (aux_sym_1850 β).2, mul_assoc, ← mul_assoc (aux_sym_345 β.1), ← this, mul_assoc, (aux_sym_1850 β).1, mul_one]
theorem aux_iff_lem_673 : aux_sym_3505 ρ 1 a ↔ ∀ x, ρ (a.map Int.cast *ᵥ x) = ρ x := forall_congr' fun x => by
  rw [show aux_sym_345 (1 : aux_sym_5458 (g + r)).1 = 1 from aux_eq_lem_9282, mul_one, one_mul]
theorem aux_sym_3505.ad (K : Type) [Field K] [CharZero K] (p : AuxNs3229 β) (h : aux_sym_3505 ρ β a) : aux_sym_7833 ρ K (β.1.map Int.cast) (a.map Int.cast) :=
  ⟨(aux_lem_21184 K).1 β.2, (aux_iff_lem_117 K).1 p, aux_decl_33 K fun i => by
    have := congrArg (·.map (Rat.castHom K)) (h (Pi.single i 1))
    simp only [Matrix.map_mul] at this
    rw [show (Pi.single i 1 : aux_sym_3583 n K) = aux_decl_221 K (Pi.single i 1) from funext fun j => by by_cases e : j = i <;> simp [aux_decl_221, e],
      ← aux_eq_lem_3672, aux_eq_lem_5313, aux_eq_lem_5313, show β.1.map (Int.cast : ℤ → K) = (aux_sym_345 β.1).map (Rat.castHom K) by ext; simp [aux_sym_345]]
    exact this⟩
theorem aux_exists_lem_412 (Q : aux_sym_5800 𝔲 D ρ) (p : AuxNs3229 β) (p' : AuxNs3229 β⁻¹) : ∃ a, aux_sym_3505 ρ β a := by
  have s : (aux_sym_345 (β⁻¹).1)ᵀ * J _ ℚ * aux_sym_345 (β⁻¹).1 = J _ ℚ := SymplecticGroup.mem_iff'.1 ((aux_lem_21184 ℚ).1 (β⁻¹).2)
  have s1 : J _ ℚ * aux_sym_345 β.1 = (aux_sym_345 (β⁻¹).1)ᵀ * J _ ℚ := by rw [← s, mul_assoc, (aux_sym_1850 β).2, mul_one, s]
  have s2 : (aux_sym_345 β.1)ᵀ * J _ ℚ = J _ ℚ * aux_sym_345 (β⁻¹).1 := by
    have := congrArg transpose s1
    rwa [transpose_mul, transpose_mul, transpose_transpose, J_transpose, mul_neg, neg_mul, neg_inj] at this
  have : ∀ i, ∃ b, ρ (aux_sym_7755 b) = aux_sym_345 β.1 * ρ (Pi.single i 1) * aux_sym_345 (β⁻¹).1 := fun i => by
    obtain ⟨B, eB⟩ := (Q.int (Pi.single i 1)).1 ⟨Pi.single i 1, funext fun j => by by_cases e : j = i <;> simp [aux_sym_7755, e]⟩
    obtain ⟨u, c, v⟩ := (Q.aux_sym_4391 _).2 ⟨Pi.single i 1, rfl⟩
    obtain ⟨x, e⟩ := (Q.aux_sym_4391 (aux_sym_345 β.1 * ρ (Pi.single i 1) * aux_sym_345 (β⁻¹).1)).1 ⟨by
      rw [aux_sym_2941, transpose_mul, transpose_mul, mul_assoc, mul_assoc, s2, ← mul_assoc (J _ ℚ), ← mul_assoc (J _ ℚ), s1,
        ← mul_assoc _ (J _ ℚ), mul_assoc _ (J _ ℚ) (ρ _), mul_assoc _ (J _ ℚ * _), ← mul_add, ← add_mul, u, zero_mul, mul_zero], c, fun j => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, show aux_sym_345 (β⁻¹).1 *ᵥ _ = _ from (aux_iff_lem_117 ℚ).1 p' j, v, mulVec_smul,
        show aux_sym_345 β.1 *ᵥ _ = _ from (aux_iff_lem_117 ℚ).1 p j]⟩
    obtain ⟨b, rfl⟩ := (Q.int x).2 ⟨β.1 * B * (β⁻¹).1, by rw [e, eB, aux_sym_2869, aux_sym_2869]⟩
    exact ⟨b, e⟩
  choose b hb using this
  refine ⟨(of b)ᵀ, aux_decl_33 ℚ fun i => ?_⟩
  rw [mulVec_single_one]
  change ρ (aux_sym_7755 (b i)) * _ = _
  rw [hb, mul_assoc, (aux_sym_1850 β).2, mul_one]
theorem aux_exists_lem_86 (M2 : auxDef_12460) (Q : aux_sym_5800 𝔲 D ρ) (β : aux_sym_5458 (g + r)) (p : AuxNs3229 β) : ∃ γ : aux_sym_5527 n, aux_sym_3505 ρ β γ.1 := by
  obtain ⟨G, hG⟩ := (M2 g r).2.1
  have p' := (hG _).1 (G.inv_mem ((hG β).2 p))
  obtain ⟨a, h⟩ := aux_exists_lem_412 Q p p'
  obtain ⟨a', h'⟩ := aux_exists_lem_412 Q p' (by rwa [inv_inv])
  have e : a * a' = 1 := Matrix.map_injective (Int.cast_injective (α := ℚ)) (aux_decl_794 fun x => by
    have := h.mul h'
    rw [mul_inv_cancel, aux_iff_lem_673] at this
    simpa using Q.inj (this x))
  exact ⟨⟨a, a', e, mul_eq_one_comm.1 e⟩, h⟩
theorem aux_exists_lem_331 (l1 : aux_sym_9078.AuxNs382) (aux_sym_1247 : aux_sym_9078.AuxNs459) (M : auxDef_11792) (M2 : auxDef_12460) (aux_sym_9823 : auxDef_11251) (Q : aux_sym_5800 𝔲 D ρ) {μ₀} (pt : ∀ μ, μ ∈ aux_sym_94 D μ₀ ↔ ∃ T, aux_sym_6738 ρ T μ)
    {δ : aux_sym_5527 n} (h : auxDef_4889 D μ₀ (aux_sym_7426 ℝ δ)) {z} (hz : aux_sym_7426 ℚ δ *ᵥ D.w = D.w + (2 : ℚ) • aux_sym_7755 z) : ∃ β, AuxNs3229 β ∧ aux_sym_3505 ρ β δ.1 := by
  obtain ⟨l, hl⟩ := ρ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Q.inj)
  obtain ⟨φ, e⟩ : ∃ φ : AuxNs196 (g + r) ℚ →ₗ[ℚ] AuxNs196 (g + r) ℚ, ∀ x, φ (ρ x) = ρ (aux_sym_7426 ℚ δ *ᵥ x) :=
    ⟨ρ ∘ₗ (aux_sym_7426 ℚ δ).mulVecLin ∘ₗ l, fun x => congrArg (fun y => ρ (aux_sym_7426 ℚ δ *ᵥ y)) (LinearMap.congr_fun hl x)⟩
  have pr : ∀ x, auxDef_2505 (ρ x) := fun x => (Q.aux_sym_4391 _).2 ⟨x, rfl⟩
  have aux_sym_4725 : (2 * I : ℂ) ≠ 0 := by simp
  refine (conj l1 aux_sym_1247 M M2 aux_sym_9823 (φ := φ) ⟨fun A s => ?_, fun A B s s' => ?_, fun A s => ?_, fun S q => ?fx⟩ (fun A s z => ?_) (fun A s z => ?_)
    ⟨-ρ (aux_sym_7755 z), (aux_iff_lem_2074.2 ((Q.int _).1 ⟨z, rfl⟩)).aux_sym_191, by
      rw [← neg_neg (aux_sym_237 g r), ← Q.w, map_neg, e, hz, map_add, map_smul, neg_add, smul_neg]⟩
    fun T t A s c => ?_).imp fun β q => ⟨q.1, fun x => (congrArg (· * _) (e x).symm).trans (q.2 _ (pr x))⟩
  case fx =>
    obtain ⟨x, ex⟩ := (Q.aux_sym_4391 _).1 (P M 0 0 aux_decl_149 q)
    have : ad D.L ℚ D.w *ᵥ x = (2 : ℚ) • x := Q.inj (by
      rw [Q.aux_sym_1028, Q.w, map_smul, ex, neg_mul, mul_neg, neg_sub_neg, aux_sym_237, aux_sym_6691 M aux_decl_149, smul M]; simp [aux_lem_25542])
    rw [← ex, e, aux_decl_329 ℝ ((aux_eq_lem_3672 ℝ _ x).trans (h.2.2.1 _ (show ad D.L ℝ _ *ᵥ _ = _ by
      rw [← aux_eq_lem_8921, this]; ext; simp [aux_decl_221])))]
  all_goals obtain ⟨x, rfl⟩ := (Q.aux_sym_4391 _).1 s
  · exact e x ▸ pr _
  · obtain ⟨y, rfl⟩ := (Q.aux_sym_4391 _).1 s'
    rw [← Q.aux_sym_1028, e, e, e, ← Q.aux_sym_1028]
    refine congrArg ρ (aux_decl_329 ℝ ?_)
    rw [aux_eq_lem_3672, aux_eq_lem_8921, aux_eq_lem_8921, aux_eq_lem_3672, aux_eq_lem_3672, mulVec_mulVec, h.2.1, mulVec_mulVec]
  · exact ⟨_, pr (aux_sym_7426 ℚ δ⁻¹ *ᵥ x), by rw [e, mulVec_mulVec, (aux_eq_lem_10532 δ).1, one_mulVec]⟩
  · rw [← one_mulVec x, ← (aux_eq_lem_10532 δ).2, ← mulVec_mulVec, Q.inj ((e x).symm.trans (z.trans (map_zero _).symm)), mulVec_zero, map_zero]
  · obtain ⟨b, rfl⟩ := (Q.int x).2 (aux_iff_lem_2074.1 z)
    exact e _ ▸ aux_iff_lem_2074.2 ((Q.int _).1 ⟨_, (aux_eq_lem_15569 _ b).symm⟩)
  · obtain ⟨T', t', c'⟩ := (pt _).1 (h.2.2.2.le ⟨(2 * I : ℂ)⁻¹ • aux_decl_221 ℂ x, (pt _).2 ⟨T, t, by
      rw [map_smul, smul_inv_smul₀ aux_sym_4725, aux_eq_lem_5313]; exact c⟩, rfl⟩)
    refine ⟨T', t', ?_⟩
    beta_reduce at c'
    rw [c', e, mulVec_smul, map_smul, smul_inv_smul₀ aux_sym_4725, show (aux_sym_7426 ℝ δ).map ofReal = δ.1.map Int.cast by ext; simp, ← aux_eq_lem_3672, aux_eq_lem_5313]
    rfl

theorem aux_lem_11439 (l1 : aux_sym_9078.AuxNs382) (aux_sym_1247 : aux_sym_9078.AuxNs459) (M : auxDef_11792) (M2 : auxDef_12460) (aux_sym_9823 : auxDef_11251) (aux_sym_8060 : auxDef_2992) (aux_sym_3069 : auxDef_13247) : auxDef_12049 := by
  rintro n g r 𝔲 D ρ T₀ μ₀ Q h₀ Λ hΛ ⟨G, hG⟩
  choose! A hA using aux_exists_lem_86 M2 Q
  obtain ⟨w, aux_sym_8790⟩ := (Q.int D.w).2 (aux_iff_lem_2074.1 (Q.w ▸ (aux_decl_944 (one_mem _) aux_decl_63).aux_sym_191))
  let t := fun k : Fin n → ZMod 2 => Classical.epsilon fun γ : aux_sym_5527 n => γ ∈ S.aux_decl_700 D μ₀ ∧ (fun i => ((γ.1 *ᵥ w) i : ZMod 2)) = k
  refine ⟨⟨⟨⟨{γ | ∃ β ∈ Λ, aux_sym_3505 ρ β γ.1}, fun ⟨β, b, h⟩ ⟨β', b', h'⟩ => ⟨_, Λ.mul_mem b b', h.mul h'⟩⟩,
    1, Λ.one_mem, aux_iff_lem_673.2 fun x => by simp⟩, fun ⟨β, b, h⟩ => ⟨_, Λ.inv_mem b, h.aux_decl_130⟩⟩,
    ⟨fun γ ⟨β, b, h⟩ => (aux_sym_3069 n g r 𝔲 D ρ T₀ μ₀ Q h₀).1 _ _ (h.ad ℝ (hΛ β b)), Set.image2 (fun k β => t k * A β) Set.univ G,
      Set.finite_univ.image2 _ G.finite_toSet, fun γ h => ?_⟩,
    fun γ ⟨β, b, h⟩ => ⟨β, b, h.ad ℚ (hΛ β b)⟩, fun β b => ⟨A β, ⟨β, b, hA β (hΛ β b)⟩, (hA β (hΛ β b)).ad ℚ (hΛ β b)⟩⟩
  obtain ⟨k, h1, h2⟩ : ∃ k, t k ∈ S.aux_decl_700 D μ₀ ∧ (fun i => (((t k).1 *ᵥ w) i : ZMod 2)) = fun i => ((γ.1 *ᵥ w) i : ZMod 2) :=
    ⟨_, Classical.epsilon_spec (p := fun γ' : aux_sym_5527 n => γ' ∈ S.aux_decl_700 D μ₀ ∧ (fun i => ((γ'.1 *ᵥ w) i : ZMod 2)) = _) ⟨γ, h, rfl⟩⟩
  choose z hz using fun i => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).1 (congrFun h2 i)
  have e : aux_sym_7426 ℚ γ *ᵥ aux_sym_7755 w = aux_sym_7426 ℚ (t k) *ᵥ aux_sym_7755 w + (2 : ℚ) • aux_sym_7755 z := by
    rw [← aux_eq_lem_15569, ← aux_eq_lem_15569]
    funext i
    simp only [aux_sym_7755, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact_mod_cast eq_add_of_sub_eq' (hz i)
  obtain ⟨β, p, q⟩ := aux_exists_lem_331 l1 aux_sym_1247 M M2 aux_sym_9823 Q (aux_sym_8060 n g r 𝔲 D ρ T₀ μ₀ Q h₀).2 ((S.aux_decl_700 D μ₀).mul_mem ((S.aux_decl_700 D μ₀).inv_mem h1) h)
    (z := ((t k)⁻¹).1 *ᵥ z) (by
      rw [aux_sym_8790, aux_eq_lem_4990, ← mulVec_mulVec, e, mulVec_add, mulVec_mulVec, (aux_eq_lem_10532 _).2, one_mulVec, mulVec_smul, aux_eq_lem_15569])
  obtain ⟨β', b, p', m⟩ := hG β p
  refine ⟨_, ⟨k, trivial, β', b, rfl⟩, _, m, ?_⟩
  rw [_root_.mul_inv_rev, mul_assoc]
  exact (hA β' p').aux_decl_130.mul q
theorem aux_sym_4329 (a : AuxStruct182) : auxDef_2992 → auxDef_13247 → auxDef_12049 := aux_lem_11439 a.G.f.fld_267 a.G.f.fld_1768 a.l.aux_sym_1008 a.l.fld_164 a.l.aux_sym_8447
end AuxNs1671.AuxNs31.aux_sym_6599
