import Mathlib
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly171
import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq16
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank9

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs5964
open Matrix AuxStruct54
open Top (aux_sym_6424)


theorem zmod_iff_lem_16 {n N : ℕ} {A B : aux_sym_5046 n ℤ} :
    aux_sym_2711 N A B ↔ (Int.castRingHom (ZMod N)).mapMatrix A = (Int.castRingHom (ZMod N)).mapMatrix B := by
  constructor
  · intro h
    ext i j
    have := h i j
    rw [Matrix.sub_apply] at this
    simpa [RingHom.mapMatrix_apply] using (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 (dvd_sub_comm.1 this)
  · intro h i j
    have := congrFun (congrFun h i) j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast] at this
    rw [Matrix.sub_apply]
    exact dvd_sub_comm.1 ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 this)

theorem eq_zero_of_det_lem_3 {n : ℕ} {X S : aux_sym_5046 n ℤ} (h : X * S = 0) (d : S.det ≠ 0) : X = 0 := by
  have e : X * (S * S.adjugate) = 0 := by rw [← Matrix.mul_assoc, h, Matrix.zero_mul]
  rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one] at e
  ext i j
  have := congrFun (congrFun e i) j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, mul_eq_zero] at this
  exact this.resolve_left d

theorem eq_zero_of_prime_lem_8 {n : ℕ} (X : aux_sym_5046 n ℤ) (p : ℕ) (hp : p.Prime) (h3 : aux_sym_2711 3 X 0) (h : (X + 1) ^ p = 1) : X = 0 := by
  set φ := (Int.castRingHom (ZMod 3)).mapMatrix (m := Fin n)
  have hX : φ X = 0 := by rw [← map_zero φ]; exact zmod_iff_lem_16.1 h3
  by_cases aux_sym_838 : p = 3
  · subst aux_sym_838
    obtain ⟨B, rfl⟩ : ∃ B : aux_sym_5046 n ℤ, X = (3 : ℤ) • B := ⟨Matrix.of fun i j => X i j / 3, by
      ext i j
      have := h3 i j
      rw [Matrix.sub_apply, Matrix.zero_apply, sub_zero] at this
      have h' : (3 : ℤ) ∣ X i j := by exact_mod_cast this
      simpa using (Int.mul_ediv_cancel' h').symm⟩
    have e : (9 : ℤ) • (B * (1 + (3 : ℤ) • B + (3 : ℤ) • B ^ 2)) = 0 := by
      rw [← sub_eq_zero.2 h]
      noncomm_ring
    have e' : B * (1 + (3 : ℤ) • B + (3 : ℤ) • B ^ 2) = 0 := by
      ext i j
      have := congrFun (congrFun e i) j
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, mul_eq_zero] at this
      simpa using this
    have hB : B = 0 := by
      refine eq_zero_of_det_lem_3 e' fun d => ?_
      have : φ (1 + (3 : ℤ) • B + (3 : ℤ) • B ^ 2) = 1 := by
        have aux_sym_2634 : ∀ M : aux_sym_5046 n (ZMod 3), (3 : ℤ) • M = 0 := fun M => by
          ext i j
          simp only [Matrix.smul_apply, Matrix.zero_apply, zsmul_eq_mul]
          rw [show ((3 : ℤ) : ZMod 3) = 0 from rfl, zero_mul]
        simp only [map_add, map_one, map_zsmul, map_pow, aux_sym_2634, add_zero]
      have d' := congrArg (Int.castRingHom (ZMod 3)) d
      rw [RingHom.map_det, this, Matrix.det_one, map_zero] at d'
      exact one_ne_zero d'
    simp [hB]
  · let S : aux_sym_5046 n ℤ := ∑ m ∈ Finset.range p, X ^ m * ((p.choose (m + 1) : ℕ) : aux_sym_5046 n ℤ)
    have hS : X * S = 0 := by
      have e := (Commute.one_right X).add_pow p
      rw [Finset.sum_range_succ'] at e
      simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, h] at e
      have e2 : ∑ m ∈ Finset.range p, X ^ (m + 1) * ((p.choose (m + 1) : ℕ) : aux_sym_5046 n ℤ) = 0 := by
        simpa using e.symm
      rw [← e2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [pow_succ', Matrix.mul_assoc]
    refine eq_zero_of_det_lem_3 hS fun d => ?_
    have h_step_28861 : φ S = ((p : ℕ) : aux_sym_5046 n (ZMod 3)) := by
      simp only [S, map_sum, map_mul, map_pow, map_natCast, hX]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb; simp [zero_pow hb]
      · intro h0; exact absurd (Finset.mem_range.2 hp.pos) h0
    have d' := congrArg (Int.castRingHom (ZMod 3)) d
    rw [RingHom.map_det, h_step_28861, map_zero, ← Matrix.diagonal_natCast, Matrix.det_diagonal, Finset.prod_const] at d'
    have : ((p : ℕ) : ZMod 3) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro h_step_25092
      exact aux_sym_838 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h_step_25092).symm
    exact pow_ne_zero _ this d'

theorem aux_eq_lem_11739 {n : ℕ} (γ : GL (Fin n) ℤ) (h3 : aux_sym_2711 3 γ.1 1) (hf : IsOfFinOrder γ) : γ = 1 := by
  by_contra aux_sym_8036
  have ho : orderOf γ ≠ 1 := fun h => aux_sym_8036 (orderOf_eq_one_iff.1 h)
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd ho
  have hδ : orderOf (γ ^ (orderOf γ / p)) = p := orderOf_pow_orderOf_div hf.orderOf_pos.ne' hpd
  have aux_sym_10146 : ∀ k : ℕ, aux_sym_2711 3 (γ ^ k).1 1 := fun k => by
    rw [zmod_iff_lem_16, Units.val_pow_eq_pow_val, map_pow, zmod_iff_lem_16.1 h3, map_one, one_pow]
  have := eq_zero_of_prime_lem_8 ((γ ^ (orderOf γ / p)).1 - 1) p hp (fun i j => by simpa using aux_sym_10146 _ i j)
    (by
      have hq := pow_orderOf_eq_one (γ ^ (orderOf γ / p))
      rw [hδ] at hq
      rw [sub_add_cancel, ← Units.val_pow_eq_pow_val, hq, Units.val_one])
  have h1 : γ ^ (orderOf γ / p) = 1 := Units.ext (by simpa [sub_eq_zero] using this)
  rw [h1, orderOf_one] at hδ
  exact hp.one_lt.ne hδ

theorem norm_le_lem_235 {n : ℕ} (Q : aux_sym_5046 n ℝ) (hQ : Q.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : aux_sym_3583 n ℝ, c * ‖x‖ ^ 2 ≤ x ⬝ᵥ (Q *ᵥ x) := by
  set f : aux_sym_3583 n ℝ → ℝ := fun x => x ⬝ᵥ (Q *ᵥ x) with hfd
  have hf : Continuous f := by fun_prop
  have hom : ∀ (a : ℝ) x, f (a • x) = a ^ 2 * f x := by
    intro a x; simp only [f, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  by_cases hS : (Metric.sphere (0 : aux_sym_3583 n ℝ) 1).Nonempty
  · obtain ⟨x₀, hx₀, aux_sym_2099⟩ := (isCompact_sphere (0 : aux_sym_3583 n ℝ) 1).exists_isMinOn hS hf.continuousOn
    have x0 : x₀ ≠ 0 := by rintro rfl; simp at hx₀
    have c0 : 0 < f x₀ := by simpa [f] using hQ.dotProduct_mulVec_pos x0
    refine ⟨f x₀, c0, fun x => ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp [f]
    · have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
      have hm := isMinOn_iff.1 aux_sym_2099 (‖x‖⁻¹ • x) (by simp [norm_smul, hn.ne'])
      rw [hom] at hm
      calc f x₀ * ‖x‖ ^ 2 ≤ ‖x‖⁻¹ ^ 2 * f x * ‖x‖ ^ 2 := by gcongr
        _ = f x := by field_simp
  · refine ⟨1, one_pos, fun x => ?_⟩
    have : x = 0 := by
      by_contra hx
      exact hS ⟨‖x‖⁻¹ • x, by simp [norm_smul, (norm_pos_iff.2 hx).ne']⟩
    subst this; simp [f]

theorem aux_lem_8291 {n : ℕ} (Q : aux_sym_5046 n ℝ) (hQ : Q.PosDef) :
    {A : aux_sym_5046 n ℤ | ∀ z : aux_sym_3583 n ℝ, (A.map (Int.castRingHom ℝ) *ᵥ z) ⬝ᵥ (Q *ᵥ (A.map (Int.castRingHom ℝ) *ᵥ z)) =
      z ⬝ᵥ (Q *ᵥ z)}.Finite := by
  obtain ⟨c, c0, hc⟩ := norm_le_lem_235 Q hQ
  set K : ℝ := ∑ j : Fin n, |(Pi.single j (1 : ℝ) : aux_sym_3583 n ℝ) ⬝ᵥ (Q *ᵥ Pi.single j 1)| / c
  set B : ℤ := (⌈K⌉₊ : ℤ)
  refine (Set.finite_Icc (α := Fin n → Fin n → ℤ) (fun _ _ => -B) (fun _ _ => B)).subset fun (A : aux_sym_5046 n ℤ) hA => ?_
  have aux_sym_2926 : ∀ i j, |A i j| ≤ B := by
    intro i j
    have hcol := hA (Pi.single j 1)
    rw [Matrix.mulVec_single_one] at hcol
    have h1 : c * ‖(A.map (Int.castRingHom ℝ)).col j‖ ^ 2 ≤ |(Pi.single j (1 : ℝ) : aux_sym_3583 n ℝ) ⬝ᵥ (Q *ᵥ Pi.single j 1)| :=
      (hc _).trans (hcol.le.trans (le_abs_self _))
    have h2 : ‖(A.map (Int.castRingHom ℝ)).col j‖ ^ 2 ≤ K := by
      refine ((le_div_iff₀' c0).2 h1).trans ?_
      exact Finset.single_le_sum (f := fun j : Fin n => |(Pi.single j (1 : ℝ) : aux_sym_3583 n ℝ) ⬝ᵥ (Q *ᵥ Pi.single j 1)| / c)
        (fun j _ => div_nonneg (abs_nonneg _) c0.le) (Finset.mem_univ j)
    have h3 : ((A i j : ℝ)) ^ 2 ≤ K := by
      refine le_trans ?_ h2
      have := norm_le_pi_norm ((A.map (Int.castRingHom ℝ)).col j) i
      simp only [Matrix.col_apply, Matrix.map_apply, eq_intCast, Real.norm_eq_abs] at this
      calc ((A i j : ℝ)) ^ 2 = |(A i j : ℝ)| ^ 2 := (sq_abs _).symm
        _ ≤ _ := by gcongr
    have h4 : (|A i j| : ℝ) ≤ K := by
      rcases eq_or_ne (A i j) 0 with h0 | h0
      · rw [h0]; simp; exact le_trans (sq_nonneg _) (h0 ▸ h3)
      · have : (1 : ℝ) ≤ |(A i j : ℝ)| := by exact_mod_cast Int.one_le_abs h0
        calc (|A i j| : ℝ) = |(A i j : ℝ)| := by push_cast; rfl
          _ ≤ |(A i j : ℝ)| ^ 2 := by nlinarith
          _ = (A i j : ℝ) ^ 2 := sq_abs _
          _ ≤ K := h3
    have : (|A i j| : ℝ) ≤ (B : ℝ) := h4.trans (by simp [B]; exact Nat.le_ceil K)
    exact_mod_cast this
  exact ⟨fun i j => (abs_le.1 (aux_sym_2926 i j)).1, fun i j => (abs_le.1 (aux_sym_2926 i j)).2⟩

theorem aux_eq_lem_1087 {n : ℕ} (a b : aux_sym_5527 n) (y : aux_sym_3583 n ℝ) : aux_sym_47 (a * b) y = aux_sym_47 a (aux_sym_47 b y) := by
  show ((a.1 * b.1).map (Int.castRingHom ℝ)) *ᵥ y = (a.1.map (Int.castRingHom ℝ)) *ᵥ ((b.1.map (Int.castRingHom ℝ)) *ᵥ y)
  rw [Matrix.map_mul, Matrix.mulVec_mulVec]

theorem aux_eq_lem_14452 {n : ℕ} (y : aux_sym_3583 n ℝ) : aux_sym_47 (1 : aux_sym_5527 n) y = y := by
  show ((1 : aux_sym_5046 n ℤ).map (Int.castRingHom ℝ)) *ᵥ y = y
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]

theorem aux_lem_32128 {n : ℕ} {L : MatrixSumStruct n} {J₀ : aux_sym_3583 n ℝ} : auxDef_4889 L J₀ 1 := by
  refine ⟨fun x => by simp, ?_⟩
  rw [show aux_sym_47 (1 : aux_sym_5527 n) = id from funext aux_eq_lem_14452, Set.image_id]

theorem aux_lem_32452 {n : ℕ} {L : MatrixSumStruct n} {J₀ : aux_sym_3583 n ℝ} {a b : aux_sym_5527 n} (ha : auxDef_4889 L J₀ a) (hb : auxDef_4889 L J₀ b) :
    auxDef_4889 L J₀ (a * b) := by
  refine ⟨fun x => ?_, ?_⟩
  · show a.1 * b.1 * ad L ℤ x = ad L ℤ ((a.1 * b.1) *ᵥ x) * (a.1 * b.1)
    calc a.1 * b.1 * ad L ℤ x = a.1 * (b.1 * ad L ℤ x) := Matrix.mul_assoc _ _ _
      _ = a.1 * (ad L ℤ (b.1 *ᵥ x) * b.1) := by rw [hb.1]
      _ = (a.1 * ad L ℤ (b.1 *ᵥ x)) * b.1 := (Matrix.mul_assoc _ _ _).symm
      _ = (ad L ℤ (a.1 *ᵥ (b.1 *ᵥ x)) * a.1) * b.1 := by rw [ha.1]
      _ = ad L ℤ ((a.1 * b.1) *ᵥ x) * (a.1 * b.1) := by rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  · rw [show aux_sym_47 (a * b) = aux_sym_47 a ∘ aux_sym_47 b from funext (aux_eq_lem_1087 a b), Set.image_comp, hb.2, ha.2]

theorem aux_lem_3961 {n : ℕ} {L : MatrixSumStruct n} {J₀ : aux_sym_3583 n ℝ} {a : aux_sym_5527 n} (ha : auxDef_4889 L J₀ a) : auxDef_4889 L J₀ a⁻¹ := by
  refine ⟨fun x => ?_, ?_⟩
  · have e := ha.1 ((a⁻¹ : aux_sym_5527 n).1 *ᵥ x)
    rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec] at e
    calc (a⁻¹ : aux_sym_5527 n).1 * ad L ℤ x = (a⁻¹ : aux_sym_5527 n).1 * ad L ℤ x * (a.1 * (a⁻¹ : aux_sym_5527 n).1) := by
          rw [Units.mul_inv, Matrix.mul_one]
      _ = (a⁻¹ : aux_sym_5527 n).1 * (ad L ℤ x * a.1) * (a⁻¹ : aux_sym_5527 n).1 := by simp only [Matrix.mul_assoc]
      _ = (a⁻¹ : aux_sym_5527 n).1 * (a.1 * ad L ℤ ((a⁻¹ : aux_sym_5527 n).1 *ᵥ x)) * (a⁻¹ : aux_sym_5527 n).1 := by rw [e]
      _ = ad L ℤ ((a⁻¹ : aux_sym_5527 n).1 *ᵥ x) * (a⁻¹ : aux_sym_5527 n).1 := by rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  · ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [← ha.2] at hw
      obtain ⟨v, aux_sym_6589, rfl⟩ := hw
      rwa [← aux_eq_lem_1087, inv_mul_cancel, aux_eq_lem_14452]
    · intro hz
      refine ⟨aux_sym_47 a z, ?_, ?_⟩
      · rw [← ha.2]; exact ⟨z, hz, rfl⟩
      · rw [← aux_eq_lem_1087, inv_mul_cancel, aux_eq_lem_14452]

theorem aux_lem_22746 {n N : ℕ} {A B : aux_sym_5046 n ℤ} (ha : aux_sym_2711 N A 1) (hb : aux_sym_2711 N B 1) : aux_sym_2711 N (A * B) 1 :=
  zmod_iff_lem_16.2 (by rw [map_mul, zmod_iff_lem_16.1 ha, zmod_iff_lem_16.1 hb, map_one, one_mul])

theorem aux_lem_26939 {n M M' : ℕ} {A B : aux_sym_5046 n ℤ} (hd : M ∣ M') (h : aux_sym_2711 M' A B) : aux_sym_2711 M A B :=
  fun i j => dvd_trans (Int.natCast_dvd_natCast.2 hd) (h i j)

theorem aux_lem_28668 {D : AuxStruct54} {M : ℕ} {γ : aux_sym_5527 D.n} (h : γ ∈ D.aux_sym_5807 M) : auxDef_4889 D.L D.y₀ γ ∧ aux_sym_2711 M γ.1 1 := by
  have h' : γ ∈ Subgroup.closure {γ : aux_sym_5527 D.n | auxDef_4889 D.L D.y₀ γ ∧ aux_sym_2711 M γ.1 1} := h
  clear h
  induction h' using Subgroup.closure_induction with
  | mem x hx => exact hx
  | one => exact ⟨aux_lem_32128, fun i j => by simp⟩
  | mul x y _ _ hx hy => exact ⟨aux_lem_32452 hx.1 hy.1, aux_lem_22746 hx.2 hy.2⟩
  | inv x _ hx =>
    refine ⟨aux_lem_3961 hx.1, zmod_iff_lem_16.2 ?_⟩
    calc (Int.castRingHom (ZMod M)).mapMatrix (x⁻¹ : aux_sym_5527 D.n).1
        = (Int.castRingHom (ZMod M)).mapMatrix (x⁻¹ : aux_sym_5527 D.n).1 * (Int.castRingHom (ZMod M)).mapMatrix x.1 := by
          rw [zmod_iff_lem_16.1 hx.2, map_one, mul_one]
      _ = (Int.castRingHom (ZMod M)).mapMatrix 1 := by rw [← map_mul, Units.inv_mul]

theorem aux_mem_lem_732 {D : AuxStruct54} {M : ℕ} {γ : aux_sym_5527 D.n} (h1 : auxDef_4889 D.L D.y₀ γ) (h2 : aux_sym_2711 M γ.1 1) : γ ∈ D.aux_sym_5807 M :=
  Subgroup.subset_closure ⟨h1, h2⟩

theorem aux_mem_lem_1386 {D : AuxStruct54} {γ : aux_sym_5527 D.n} (h : auxDef_4889 D.L D.y₀ γ) {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) : aux_sym_47 γ y ∈ D.X := by
  show aux_sym_47 γ y ∈ aux_sym_94 D.L D.y₀
  rw [← h.2]; exact ⟨y, hy, rfl⟩

theorem sum_eq_lem_569 {n : ℕ} (L : MatrixSumStruct n) (x : aux_sym_3583 n ℤ) : ad L ℤ x = ∑ i, x i • L.c i := by
  simp only [ad]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1

theorem aux_eq_lem_14270 {n : ℕ} (L : MatrixSumStruct n) (g : aux_sym_5046 n ℤ) (h : ∀ x, g * ad L ℤ x = ad L ℤ (g *ᵥ x) * g) (x : aux_sym_3583 n ℝ) :
    g.map (Int.castRingHom ℝ) * ad L ℝ x = ad L ℝ (g.map (Int.castRingHom ℝ) *ᵥ x) * g.map (Int.castRingHom ℝ) := by
  set aux_sym_533 := g.map (Int.castRingHom ℝ) with h_step_52882
  set aux_sym_2847 : Fin n → aux_sym_5046 n ℝ := fun i => (L.c i).map (Int.castRingHom ℝ) with hcR
  have h_step_30699 : ∀ z : aux_sym_3583 n ℝ, ad L ℝ z = ∑ i, z i • aux_sym_2847 i := fun z => rfl
  have hb : ∀ i, g * L.c i = (∑ k, g k i • L.c k) * g := fun i => by
    have e := h (Pi.single i 1)
    have e1 : ad L ℤ (Pi.single i 1) = L.c i := by
      rw [sum_eq_lem_569]; simp [Pi.single_apply]
    have e2 : g *ᵥ Pi.single i 1 = fun k => g k i := by
      funext k; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [e1, e2, sum_eq_lem_569] at e
    exact e
  have h_step_25814 : ∀ i, aux_sym_533 * aux_sym_2847 i = (∑ k, (g k i : ℝ) • aux_sym_2847 k) * aux_sym_533 := fun i => by
    have e := congrArg (Int.castRingHom ℝ).mapMatrix (hb i)
    simp only [map_mul, map_sum, map_zsmul, RingHom.mapMatrix_apply] at e
    simp only [h_step_52882, hcR, e, ← Int.cast_smul_eq_zsmul ℝ]
  calc aux_sym_533 * ad L ℝ x = ∑ i, x i • (aux_sym_533 * aux_sym_2847 i) := by
        rw [h_step_30699, Finset.mul_sum]; simp only [Matrix.mul_smul]
    _ = ∑ i, x i • ((∑ k, (g k i : ℝ) • aux_sym_2847 k) * aux_sym_533) := by simp only [h_step_25814]
    _ = ∑ k, ∑ i, (x i * (g k i : ℝ)) • (aux_sym_2847 k * aux_sym_533) := by
        simp only [Finset.sum_mul, Matrix.smul_mul, Finset.smul_sum, smul_smul]
        exact Finset.sum_comm
    _ = (∑ k, (aux_sym_533 *ᵥ x) k • aux_sym_2847 k) * aux_sym_533 := by
        simp only [Finset.sum_mul, Matrix.smul_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Matrix.mulVec, dotProduct, Finset.sum_smul, h_step_52882, Matrix.map_apply, eq_intCast]
        refine Finset.sum_congr rfl fun i _ => by rw [mul_comm]
    _ = ad L ℝ (aux_sym_533 *ᵥ x) * aux_sym_533 := by rw [h_step_30699]

theorem trace_eq_lem_48 {n : ℕ} (L : MatrixSumStruct n) (i j : Fin n) :
    ((L.c i).map (Int.cast : ℤ → ℝ) * (L.c j).map (Int.cast : ℤ → ℝ)).trace = (((L.c i * L.c j).trace : ℤ) : ℝ) := by
  show ((L.c i).map (Int.castRingHom ℝ) * (L.c j).map (Int.castRingHom ℝ)).trace = _
  rw [← Matrix.map_mul]
  simp [Matrix.trace, Matrix.diag]

theorem trace_eq_lem_45 {n : ℕ} (L : MatrixSumStruct n) (u w : aux_sym_3583 n ℝ) : u ⬝ᵥ (aux_sym_9261 L ℝ *ᵥ w) = (ad L ℝ u * ad L ℝ w).trace := by
  calc u ⬝ᵥ (aux_sym_9261 L ℝ *ᵥ w) = ∑ i, ∑ j, u i * w j * (((L.c i * L.c j).trace : ℤ) : ℝ) := by
        simp only [dotProduct, Matrix.mulVec, aux_sym_9261, Matrix.of_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = (ad L ℝ u * ad L ℝ w).trace := by
        simp only [ad, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.trace_smul, smul_eq_mul, trace_eq_lem_48]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem aux_lem_1978 {n : ℕ} (L : MatrixSumStruct n) (y : aux_sym_3583 n ℝ) (g gi : aux_sym_5046 n ℝ) (h1 : g * gi = 1) (h2 : gi * g = 1)
    (ha : ∀ x, g * ad L ℝ x = ad L ℝ (g *ᵥ x) * g) (hy : g *ᵥ y = y) (z : aux_sym_3583 n ℝ) :
    (g *ᵥ z) ⬝ᵥ (-(aux_sym_9261 L ℝ * (1 + (2 : ℝ) • ad L ℝ y ^ 2)) *ᵥ (g *ᵥ z)) =
      z ⬝ᵥ (-(aux_sym_9261 L ℝ * (1 + (2 : ℝ) • ad L ℝ y ^ 2)) *ᵥ z) := by
  set B := (1 + (2 : ℝ) • ad L ℝ y ^ 2) with h_step_14542
  have hc : Commute g (ad L ℝ y) := by have := ha y; rw [hy] at this; exact this
  have hB : Commute g B := (Commute.one_right g).add_right ((hc.pow_right 2).smul_right 2)
  have aux_sym_5150 : ∀ w, ad L ℝ (g *ᵥ w) = g * ad L ℝ w * gi := fun w => by
    rw [ha w, Matrix.mul_assoc, h1, Matrix.mul_one]
  have key : ∀ u w : aux_sym_3583 n ℝ, (g *ᵥ u) ⬝ᵥ (aux_sym_9261 L ℝ *ᵥ (g *ᵥ w)) = u ⬝ᵥ (aux_sym_9261 L ℝ *ᵥ w) := fun u w => by
    rw [trace_eq_lem_45, trace_eq_lem_45, aux_sym_5150, aux_sym_5150]
    calc (g * ad L ℝ u * gi * (g * ad L ℝ w * gi)).trace = (g * (ad L ℝ u * ad L ℝ w) * gi).trace := by
          congr 1
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc gi g, h2, Matrix.one_mul]
      _ = (ad L ℝ u * ad L ℝ w).trace := by rw [Matrix.trace_mul_cycle, h2, Matrix.one_mul]
  simp only [Matrix.neg_mulVec, dotProduct_neg, ← Matrix.mulVec_mulVec]
  rw [show B *ᵥ (g *ᵥ z) = g *ᵥ (B *ᵥ z) by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hB.eq], key]

theorem aux_eq_lem_2139 {D : AuxStruct54} {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) {γ : aux_sym_5527 D.n} (hγ : γ ∈ D.aux_sym_5807 3) (hf : aux_sym_47 γ y = y) :
    γ = 1 := by
  have h_step_31441 : y ∈ aux_sym_8060 D.L := connectedComponentIn_subset _ _ hy
  have hQ : (-(aux_sym_9261 D.L ℝ * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2))).PosDef := h_step_31441.2
  have hmem : ∀ k : ℕ, (γ ^ k).1 ∈ {A : aux_sym_5046 D.n ℤ | ∀ z : aux_sym_3583 D.n ℝ, (A.map (Int.castRingHom ℝ) *ᵥ z) ⬝ᵥ
      ((-(aux_sym_9261 D.L ℝ * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2))) *ᵥ (A.map (Int.castRingHom ℝ) *ᵥ z)) =
      z ⬝ᵥ ((-(aux_sym_9261 D.L ℝ * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2))) *ᵥ z)} := by
    intro k
    have h_step_40333 : aux_sym_47 (γ ^ k) y = y := by
      induction k with
      | zero => rw [pow_zero]; exact aux_eq_lem_14452 y
      | succ k ih => rw [pow_succ, aux_eq_lem_1087, hf, ih]
    have hk := aux_lem_28668 (pow_mem hγ k)
    intro z
    refine aux_lem_1978 D.L y _ (((γ ^ k)⁻¹ : aux_sym_5527 D.n).1.map (Int.castRingHom ℝ)) ?_ ?_ (aux_eq_lem_14270 D.L _ hk.1.1) h_step_40333 z
    · rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
    · rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]
  have key : ∀ a b : ℕ, a < b → γ ^ a = γ ^ b → IsOfFinOrder γ := fun a b hab e =>
    isOfFinOrder_iff_pow_eq_one.2 ⟨b - a, Nat.sub_pos_of_lt hab, by
      rw [← Nat.add_sub_cancel' hab.le, pow_add] at e
      exact (mul_left_cancel (e.symm.trans (mul_one _).symm))⟩
  have hfin : IsOfFinOrder γ := by
    by_contra hno
    have inj : Function.Injective fun k : ℕ => (γ ^ k).1 := by
      intro a b hab
      have e : γ ^ a = γ ^ b := Units.ext hab
      by_contra aux_sym_8036
      rcases Nat.lt_or_gt_of_ne aux_sym_8036 with h | h
      · exact hno (key a b h e)
      · exact hno (key b a h e.symm)
    exact Set.infinite_of_injective_forall_mem inj hmem (aux_lem_8291 _ hQ)
  exact aux_eq_lem_11739 γ (aux_lem_28668 hγ).2 hfin

theorem of_complex_lem_251 {κ : Type} {a b c : κ → ℂ} (h1 : aux_sym_9078.aux_sym_5591 a b) (h2 : aux_sym_9078.aux_sym_5591 b c) : aux_sym_9078.aux_sym_5591 a c := by
  obtain ⟨s, hs, rfl⟩ := h1
  obtain ⟨t, ht, rfl⟩ := h2
  exact ⟨t * s, mul_ne_zero ht hs, by rw [smul_smul]⟩

theorem eq_of_complex_lem_380 {κ : Type} {a b : κ → ℂ} (h : aux_sym_9078.aux_sym_5591 a b) (i j : κ) : b i / b j = a i / a j := by
  obtain ⟨s, hs, rfl⟩ := h
  simp only [Pi.smul_apply, smul_eq_mul]
  exact mul_div_mul_left _ _ hs

theorem of_complex_lem_221 {κ : Type} (x : κ → ℂ) (σ : aux_sym_5908) (h : ∀ i j, σ (x i / x j) = x i / x j) :
    aux_sym_9078.aux_sym_5591 x (fun i => σ (x i)) := by
  by_cases hx : ∃ j, x j ≠ 0
  · obtain ⟨j, hj⟩ := hx
    have h_step_6372 : σ (x j) ≠ 0 := (map_ne_zero σ).2 hj
    refine ⟨σ (x j) / x j, div_ne_zero h_step_6372 hj, funext fun i => ?_⟩
    have e := h i j
    rw [map_div₀, div_eq_div_iff h_step_6372 hj] at e
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination e
  · simp only [not_exists, not_not] at hx
    refine ⟨1, one_ne_zero, funext fun i => ?_⟩
    simp [hx i]

theorem aux_lem_12861 {D : AuxStruct54} (C : D.AuxNs171) {σ : aux_sym_5908} {y : aux_sym_3583 D.n ℝ} {u u' : ℕ → aux_sym_5046 D.n ℤ}
    (hu : C.AuxNs1714 σ y y u) (hu' : C.AuxNs1714 σ y y u') {N : ℕ} (hN : 0 < N) : aux_sym_2711 N (u N) (u' N) := by
  have hy := (C.wf σ y y u hu).1
  obtain ⟨u₁, h1, h_step_48525⟩ := C.inv σ y y u hu
  have hm := C.mul σ.symm σ y y y u₁ u' h1 hu'
  rw [show σ.symm.trans σ = RingEquiv.refl ℂ from RingEquiv.ext fun a => σ.apply_symm_apply a] at hm
  obtain ⟨γ, hγ, h_step_32959, h_step_50246⟩ := (C.one y hy y _).1 hm
  have h_step_33313 := aux_eq_lem_2139 hy hγ h_step_32959.symm
  subst h_step_33313
  have e1 : aux_sym_2711 N (u' N * u₁ N) 1 := h_step_50246 N hN
  have e2 : aux_sym_2711 N (u₁ N * u N) 1 := h_step_48525 N hN
  rw [zmod_iff_lem_16] at e1 e2 ⊢
  calc (Int.castRingHom (ZMod N)).mapMatrix (u N)
      = (Int.castRingHom (ZMod N)).mapMatrix (u' N * u₁ N) * (Int.castRingHom (ZMod N)).mapMatrix (u N) := by
        rw [e1, map_one, one_mul]
    _ = (Int.castRingHom (ZMod N)).mapMatrix (u' N) * (Int.castRingHom (ZMod N)).mapMatrix (u₁ N * u N) := by
        rw [map_mul, map_mul, mul_assoc]
    _ = (Int.castRingHom (ZMod N)).mapMatrix (u' N) := by rw [e2, map_one, mul_one]

theorem aux_mem_lem_1894 {D : AuxStruct54} (C : D.AuxNs171) {k : aux_sym_6424} {y : aux_sym_3583 D.n ℝ} (aux_sym_7472 : C.AuxStruct101 k y) {M : ℕ} (hM : 0 < M) (h3 : 3 ∣ M)
    {σ : aux_sym_5908} (hk : aux_sym_34 k σ) (hζ : σ (C.ζ M) = C.ζ M) :
    ∃ γ ∈ D.aux_sym_5807 3, ∃ u, C.AuxNs1714 σ y (aux_sym_47 γ y) u ∧ aux_sym_2711 M (u M) 1 ∧
      aux_sym_9078.aux_sym_5591 (fun i => σ (C.θ M y i)) (C.θ M (aux_sym_47 γ y)) := by
  obtain ⟨hy, -, h_step_50914, hr⟩ := aux_sym_7472
  obtain ⟨y', u, hm, hc⟩ := (C.ex M σ hM h3 hζ).1 y hy
  have hconj := (C.ex M σ hM h3 hζ).2 y y' u hm hc
  have hc3 : aux_sym_2711 3 (u 3) 1 := (C.wf σ y y' u hm).2.2.1
  have h_step_7239 := (C.ex 3 σ (by norm_num) dvd_rfl (hk _ h_step_50914)).2 y y' u hm hc3
  have hp3 : aux_sym_9078.aux_sym_5591 (C.θ 3 y) (C.θ 3 y') :=
    of_complex_lem_251 (of_complex_lem_221 (C.θ 3 y) σ fun i j => hk _ (hr i j)) h_step_7239.2.2
  obtain ⟨γ, hγ, rfl⟩ := ((C.base 3 (by norm_num) dvd_rfl).1.sep y hy y' hconj.2.1).1 hp3
  exact ⟨γ, hγ, u, hm, hc, hconj.2.2⟩

theorem aux_eq_lem_9536 {D : AuxStruct54} (C : D.AuxNs171) {M : ℕ} (hM : 0 < M) (h3 : 3 ∣ M) {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X)
    {γ γ₀ : aux_sym_5527 D.n} (hγ : γ ∈ D.aux_sym_5807 3) (h_step_41139 : γ₀ ∈ D.aux_sym_5807 3) (he : aux_sym_2711 M γ.1 γ₀.1) (i j : Fin (C.r M)) :
    C.θ M (aux_sym_47 γ y) i / C.θ M (aux_sym_47 γ y) j = C.θ M (aux_sym_47 γ₀ y) i / C.θ M (aux_sym_47 γ₀ y) j := by
  have hδ : γ * γ₀⁻¹ ∈ D.aux_sym_5807 M := aux_mem_lem_732 (aux_lem_28668 (mul_mem hγ (inv_mem h_step_41139))).1 (zmod_iff_lem_16.2 (by
      rw [Units.val_mul, map_mul, zmod_iff_lem_16.1 he, ← map_mul, Units.mul_inv]))
  have hx₀ : aux_sym_47 γ₀ y ∈ D.X := aux_mem_lem_1386 (aux_lem_28668 h_step_41139).1 hy
  have hx : aux_sym_47 γ y ∈ D.X := aux_mem_lem_1386 (aux_lem_28668 hγ).1 hy
  have aux_sym_5649 := ((C.base M hM h3).1.sep _ hx₀ _ hx).2 ⟨γ * γ₀⁻¹, hδ, by rw [← aux_eq_lem_1087, inv_mul_cancel_right]⟩
  exact eq_of_complex_lem_380 aux_sym_5649 i j

theorem aux_lem_31668 {D : AuxStruct54} (C : D.AuxNs171) {k : aux_sym_6424} {y : aux_sym_3583 D.n ℝ} (aux_sym_7472 : C.AuxStruct101 k y) {M : ℕ} (hM : 0 < M) (h3 : 3 ∣ M)
    (i j : Fin (C.r M)) : IsIntegral ℚ (C.θ M y i / C.θ M y j) := by
  have hy := aux_sym_7472.1
  haveI : FiniteDimensional ℚ k := aux_sym_7472.2.1
  have hζ : IsIntegral ℚ (C.ζ M) := (C.base M hM h3).2.isIntegral
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {C.ζ M}) := IntermediateField.adjoin.finiteDimensional hζ
  set k' : aux_sym_6424 := k ⊔ IntermediateField.adjoin ℚ {C.ζ M} with hk'
  haveI : FiniteDimensional ℚ k' := inferInstance
  haveI : NeZero M := ⟨hM.ne'⟩
  classical
  let g : aux_sym_5046 D.n (ZMod M) → ℂ := fun c => if h : ∃ γ ∈ D.aux_sym_5807 3, (Int.castRingHom (ZMod M)).mapMatrix γ.1 = c then
      C.θ M (aux_sym_47 h.choose y) i / C.θ M (aux_sym_47 h.choose y) j else 0
  have h_step_9405 : {z | ∃ σ : ℂ ≃+* ℂ, (∀ e ∈ k'.toSubfield, σ e = e) ∧ z = σ (C.θ M y i / C.θ M y j)} ⊆ Set.range g := by
    rintro z ⟨σ, hσ, rfl⟩
    have hk : aux_sym_34 k σ := fun a ha => hσ a (le_sup_left (a := k) ha)
    have h_step_4326 : σ (C.ζ M) = C.ζ M :=
      hσ _ (le_sup_right (a := k) (IntermediateField.mem_adjoin_simple_self ℚ (C.ζ M)))
    obtain ⟨γ, hγ, u, -, -, aux_sym_5649⟩ := aux_mem_lem_1894 C aux_sym_7472 hM h3 hk h_step_4326
    have hex : ∃ γ' ∈ D.aux_sym_5807 3, (Int.castRingHom (ZMod M)).mapMatrix γ'.1 = (Int.castRingHom (ZMod M)).mapMatrix γ.1 :=
      ⟨γ, hγ, rfl⟩
    refine ⟨(Int.castRingHom (ZMod M)).mapMatrix γ.1, ?_⟩
    simp only [g, dif_pos hex]
    rw [aux_eq_lem_9536 C hM h3 hy hex.choose_spec.1 hγ (zmod_iff_lem_16.2 hex.choose_spec.2) i j, eq_of_complex_lem_380 aux_sym_5649 i j, map_div₀]
  have h_step_45713 : Countable k'.toSubfield := (Module.finBasis ℚ k').equivFun.injective.countable
  have halg := (aux_sym_9078.F.aux_lem_26161 aux_sym_9078.F.aux_lem_3728 k'.toSubfield h_step_45713).2.1 _ ((Set.finite_range g).countable.mono h_step_9405)
  have hint : IsIntegral k' (C.θ M y i / C.θ M y j) := IsAlgebraic.isIntegral halg
  exact isIntegral_trans _ hint

theorem aux_exists_lem_203 {D : AuxStruct54} (C : D.AuxNs171) {k : aux_sym_6424} {y : aux_sym_3583 D.n ℝ} (aux_sym_7472 : C.AuxStruct101 k y) {M : ℕ} (hM : 0 < M) :
    ∃ E : aux_sym_6424, FiniteDimensional ℚ E ∧ ∀ σ u, aux_sym_34 E σ → C.AuxNs1714 σ y y u → aux_sym_2711 M (u M) 1 := by
  have hM' : 0 < 3 * M := by omega
  have h3 : 3 ∣ 3 * M := dvd_mul_right 3 M
  have hy := aux_sym_7472.1
  set S : Set ℂ := insert (C.ζ (3 * M)) (Set.range fun aux_sym_9412 : Fin (C.r (3 * M)) × Fin (C.r (3 * M)) =>
    C.θ (3 * M) y aux_sym_9412.1 / C.θ (3 * M) y aux_sym_9412.2) with hS
  haveI : Finite S := ((Set.finite_range _).insert _).to_subtype
  refine ⟨IntermediateField.adjoin ℚ S, IntermediateField.finiteDimensional_adjoin ?_, fun σ u hE hu => ?_⟩
  · rintro x (rfl | ⟨aux_sym_9412, rfl⟩)
    · exact (C.base _ hM' h3).2.isIntegral
    · exact aux_lem_31668 C aux_sym_7472 hM' h3 aux_sym_9412.1 aux_sym_9412.2
  · have hζ : σ (C.ζ (3 * M)) = C.ζ (3 * M) := hE _ (IntermediateField.subset_adjoin ℚ S (Set.mem_insert _ _))
    have hr : ∀ i j, σ (C.θ (3 * M) y i / C.θ (3 * M) y j) = C.θ (3 * M) y i / C.θ (3 * M) y j := fun i j =>
      hE _ (IntermediateField.subset_adjoin ℚ S (Set.mem_insert_of_mem _ ⟨(i, j), rfl⟩))
    obtain ⟨y', u', hm, hc⟩ := (C.ex _ σ hM' h3 hζ).1 y hy
    have hconj := (C.ex _ σ hM' h3 hζ).2 y y' u' hm hc
    have hp : aux_sym_9078.aux_sym_5591 (C.θ (3 * M) y) (C.θ (3 * M) y') := of_complex_lem_251 (of_complex_lem_221 _ σ hr) hconj.2.2
    obtain ⟨γ, hγ, rfl⟩ := ((C.base _ hM' h3).1.sep y hy y' hconj.2.1).1 hp
    have hl := aux_lem_28668 hγ
    have h_step_30693 : γ ∈ D.aux_sym_5807 3 := aux_mem_lem_732 hl.1 (aux_lem_26939 h3 hl.2)
    have hb : C.AuxNs1714 (RingEquiv.refl ℂ) (aux_sym_47 γ y) y (fun _ => (γ⁻¹ : aux_sym_5527 D.n).1) :=
      (C.one _ hconj.2.1 y _).2 ⟨γ⁻¹, inv_mem h_step_30693, by rw [← aux_eq_lem_1087, inv_mul_cancel, aux_eq_lem_14452],
        fun N _ i j => by simp⟩
    have hmm := C.mul σ (RingEquiv.refl ℂ) y (aux_sym_47 γ y) y u' _ hm hb
    rw [show σ.trans (RingEquiv.refl ℂ) = σ from RingEquiv.ext fun _ => rfl] at hmm
    have e1 : aux_sym_2711 M (u M) ((γ⁻¹ : aux_sym_5527 D.n).1 * u' M) := aux_lem_12861 C hu hmm hM
    have e2 : aux_sym_2711 M (γ⁻¹ : aux_sym_5527 D.n).1 1 := aux_lem_26939 (dvd_mul_left M 3) (aux_lem_28668 (inv_mem hγ)).2
    have aux_sym_7858 : aux_sym_2711 M (u' M) 1 := by
      have w := (C.wf σ y (aux_sym_47 γ y) u' hm).2.2.2.1 M (3 * M) hM' (dvd_mul_left M 3)
      rw [zmod_iff_lem_16] at w ⊢
      rw [w]
      exact zmod_iff_lem_16.1 (aux_lem_26939 (dvd_mul_left M 3) hc)
    rw [zmod_iff_lem_16] at e1 ⊢
    rw [e1, map_mul, zmod_iff_lem_16.1 e2, zmod_iff_lem_16.1 aux_sym_7858, map_one, one_mul]

theorem aux_lem_22278 : auxDef_5734 := fun _ C _ _ aux_sym_7472 _ hM =>
  ⟨fun _ _ _ hu hu' => aux_lem_12861 C hu hu' hM, aux_exists_lem_203 C aux_sym_7472 hM⟩

end aux_sym_6671.AuxNs5964
