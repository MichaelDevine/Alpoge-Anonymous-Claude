import Proofs.Matrix.MatrixSubmoduleLinearMapLt2
import Proofs.Complex.ComplexMod19
import Proofs.General.Det9
import Proofs.MvPolynomial.MvpolyPolyMatrixIff11
import Proofs.MvPolynomial.MvpolyMatrixSubmodule81
import Proofs.Convex.ConvexMvpolyMatrix10

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.aux_sym_6270
open Matrix Complex aux_sym_6671.L aux_sym_6671.aux_sym_10278 aux_sym_6671.aux_sym_10278.A
open W (aux_sym_11009 auxDef_194 aux_sym_8415 aux_sym_816 AuxNs79 Int)
open aux_sym_10665 (auxDef_10560 aux_sym_364 AuxNs1402)
open aux_sym_10665.P (aux_sym_4150)
open N (AuxNs120 complexDef_122)
open Z.aux_sym_4567 (aux_lem_27576 aux_lem_24750 aux_lem_4067)

theorem aux_le_lem_1097 {A κ : Type} [Fintype κ] {Y : Set A} {k : ℕ} {a : A → ℂ} {b : A → κ → ℂ} (h : Int Y Set.univ k a b) :
    ∃ C : ℝ, ∀ y ∈ Y, ‖a y‖ ≤ C * ‖b y‖ ^ k := by
  obtain ⟨P, m, p, e⟩ := h
  let c := 1 + ∑ i ∈ Finset.range P.natDegree, ∑ μ ∈ (P.coeff i).support, ‖(P.coeff i).coeff μ‖
  have c1 : 1 ≤ c := le_add_of_nonneg_right (by positivity)
  refine ⟨_ * c, fun y hy => (W.AuxNs6544.aux_sym_196 (Finset.range P.natDegree) id (fun i => MvPolynomial.eval (b y) (P.coeff i)) P.natDegree
    (c * ‖b y‖ ^ k) (a y) (by positivity) (fun _ => Finset.mem_range.1) (fun i hi => ?_) ?_).trans_eq (mul_assoc _ _ _).symm⟩
  · rw [MvPolynomial.eval_eq, mul_pow, ← pow_mul']
    refine (norm_sum_le_of_le _ (n := fun μ => ‖(P.coeff i).coeff μ‖ * ‖b y‖ ^ ((P.natDegree - i) * k)) fun μ t => ?_).trans ?_
    · rw [norm_mul, norm_prod, ← (p i).1 (MvPolynomial.mem_support_iff.1 t), Finsupp.weight_apply, Finsupp.sum,
        ← Finset.prod_pow_eq_pow_sum]
      gcongr with j
      simpa using pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (b y) j) _
    · rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (((Finset.single_le_sum (f := fun i => ∑ μ ∈ (P.coeff i).support, ‖(P.coeff i).coeff μ‖)
        (fun _ _ => by positivity) hi).trans (le_add_of_nonneg_left zero_le_one)).trans
          (le_self_pow₀ c1 (Nat.sub_ne_zero_of_lt (Finset.mem_range.1 hi)))) (by positivity)
  · rw [← e y hy, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, m.coeff_natDegree, map_one, one_mul, add_comm]; rfl
variable {H D : AuxStruct54} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {N X : ℕ}
theorem eq_of_complex_lem_828 (a : D.AuxNs3719) (t : ℂ) (z : Fin a.m → ℂ) : a.aux_sym_4347 (t • z) = t • a.aux_sym_4347 z := by
  simp only [AuxStruct54.AuxNs3719.aux_sym_4347, Finset.smul_sum, Pi.smul_apply, smul_assoc]
theorem complex_lem_26 (a : D.AuxNs3719) (z : Fin a.m → ℂ) : aux_sym_4569 (fun t => D.e2 (a.aux_sym_4347 ((t : ℂ) • z))) (ad D.L ℂ (a.aux_sym_4347 z)) :=
  ⟨by simp [eq_of_complex_lem_828, aux_sym_10665.Y.aux_eq_lem_1009, -zero_smul, zero_smul ℂ (a.aux_sym_4347 z)], fun s t => by simp only [ofReal_add, add_smul, eq_of_complex_lem_1092], fun l => by
    convert (((hasDerivAt_id (0 : ℝ)).smul_const (l (ad D.L ℂ (a.aux_sym_4347 z)))).const_add (l 1)).add ((hasDerivAt_pow 2 (0 : ℝ)).smul_const
      (l ((2 : ℂ)⁻¹ • ad D.L ℂ (a.aux_sym_4347 z) ^ 2))) using 1
    · funext t
      dsimp only
      rw [eq_of_complex_lem_828, AuxStruct54.e2, aux_sym_8511, coe_smul, smul_pow, smul_comm, map_add, map_add, map_smul, map_smul]; rfl
    · simp⟩
abbrev aux_sym_5375 (φ : Matrix (Fin D.n) (Fin H.n) ℚ) : aux_sym_5898 D.n := (⊤ : aux_sym_5898 H.n).map φ.mulVecLin
variable (s' : auxDef_194 H) (s : auxDef_194 D) (b : aux_sym_8415 H D φ N X)
include s' s b
theorem aux_eq_lem_15017 : D.aux_sym_5787 (aux_sym_5375 φ) (aux_sym_4062 φ *ᵥ H.y₀) ∧ D.aux_sym_179 (aux_sym_5375 φ) (aux_sym_4062 φ *ᵥ H.y₀) = (aux_sym_4062 φ).mulVec '' H.X := by
  obtain ⟨h, e, -⟩ := aux_lem_30637 s' s b
  refine ⟨aux_lem_4423 ⟨b.2.2.2.1 _ aux_sym_4150, by rintro _ ⟨u, -, rfl⟩ _ ⟨v, -, rfl⟩; exact ⟨_, trivial, (aux_sym_6373 (b.2.2.1 u).symm v).symm⟩,
    aux_lem_7492 φ ▸ ⟨_, aux_lem_29828, rfl⟩⟩, Set.ext fun x => ⟨fun ⟨m, k⟩ => ?_, ?_⟩⟩
  · obtain ⟨v, -, k⟩ := (aux_lem_7492 φ).le k
    obtain rfl : aux_sym_4062 φ *ᵥ (v + H.y₀) = x := (mulVec_add _ _ _).trans (add_eq_of_eq_sub k)
    exact ⟨_, h.aux_decl_16 (by positivity) (by rwa [add_zero]), rfl⟩
  · rintro ⟨y, m, rfl⟩
    exact ⟨b.2.2.2.1 y m, aux_lem_7492 φ ▸ ⟨y - H.y₀, aux_lem_29828, map_sub _ _ _⟩⟩
theorem aux_sym_1026 {Z : aux_sym_3583 H.n ℂ} {x y : aux_sym_3583 H.n ℝ} (m : y ∈ H.X) : D.aux_sym_1065 ((aux_sym_4062 φ).map ofReal *ᵥ Z) (aux_sym_4062 φ *ᵥ x) (aux_sym_4062 φ *ᵥ y) ↔ H.aux_sym_1065 Z x y := by
  have h := (aux_lem_30637 s' s b).1
  simpa only [add_zero, complexDef_122, AuxStruct54.aux_sym_1065] using h.aux_sym_79 (x := x) (h.e2 Z) (by rw [aux_lem_28124, map_zero, mulVec_zero]) m
theorem pull (sl : aux_sym_10665.complexEventuallyNhdsDef_4) (a : D.AuxNs3719) (n : ∀ j, aux_sym_7755 (a.N j) ∈ aux_sym_5375 φ) : ∃ (a' : H.AuxNs3719) (ζ : (Fin a.m → ℂ) → Fin a'.m → ℂ),
    ∀ z, (aux_sym_4062 φ).map ofReal *ᵥ a'.aux_sym_4347 (ζ z) = a.aux_sym_4347 z ∧ ((∀ j, 0 ≤ (z j).im) → ∀ j, 0 ≤ (ζ z j).im) := by
  choose v _ aux_sym_6589 using n
  obtain ⟨d, d0, hd⟩ := aux_lem_1216 (of v)
  choose n hn using fun i j => Subring.mem_bot.1 (hd i j)
  obtain ⟨ψ, l⟩ := aux_lem_32772 b.2.1
  have e : ∀ j, φ *ᵥ aux_sym_7755 (n j) = aux_sym_7755 ((d : ℤ) • a.N j) := fun j => by
    rw [show aux_sym_7755 (n j) = (d : ℚ) • v j from funext (hn j), mulVec_smul, show φ *ᵥ v j = _ from aux_sym_6589 j]
    exact funext fun i => by simp [aux_sym_7755]
  let f := fun k => (Int.castRingHom ℚ).mapMatrix (m := Fin k)
  have w : ∀ j, f _ ((d : ℤ) • ad D.L ℤ (a.N j)) * φ = φ * f _ (ad H.L ℤ (n j)) := fun j => by
    rw [← aux_sym_8511, ← aux_sym_10665.Y.aux_eq_lem_15097, ← aux_sym_10665.Y.aux_eq_lem_15097]
    exact (congrArg (ad D.L ℚ · * φ) (e j)).symm.trans (b.2.2.1 _).symm
  have cm : ∀ k (A : aux_sym_5046 k ℤ) x, aux_sym_7755 (A *ᵥ x) = f k A *ᵥ aux_sym_7755 x := fun k A x => funext fun i => RingHom.map_mulVec (Int.castRingHom ℚ) A x i
  have aux_sym_7014 : ∀ z : Fin a.m → ℂ, (aux_sym_4062 φ).map ofReal *ᵥ (∑ j, z j • fun i => (n j i : ℂ)) = a.aux_sym_4347 ((d : ℂ) • z) := fun z => by
    rw [mulVec_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mulVec_smul, show (fun i => (n j i : ℂ)) = aux_sym_135 (aux_sym_8218 (aux_sym_7755 (n j))) from funext fun i => by simp [aux_sym_135, aux_sym_8218, aux_sym_7755], ← eq_of_matrix_lem_759, eq_of_matrix_lem_481, e]
    exact funext fun i => by simp [aux_sym_135, aux_sym_8218, aux_sym_7755, mul_left_comm, mul_assoc]
  refine ⟨⟨a.m, n, ∅, ⟨isCompact_empty, Set.empty_subset _⟩, Fintype.linearIndependent_iff.2 fun g t j => ?_, fun i j k => ⟨?_, ?_⟩,
    fun z p x m => ?_, ⟨0, fun _ _ _ => False.elim⟩⟩, fun z => (d : ℂ)⁻¹ • z, fun z => ⟨(aux_sym_7014 _).trans (by
      rw [smul_inv_smul₀ (Nat.cast_ne_zero.2 d0.ne')]), fun p j => by simpa using mul_nonneg (by positivity) (p j)⟩⟩
  · have := aux_sym_7014 fun j => g j
    rw [show ∑ j, _ = (0 : aux_sym_3583 H.n ℂ) from funext fun i => by simpa using congrArg (Int.cast : ℤ → ℂ) (congrFun t i), mulVec_zero,
      eq_of_complex_lem_828, eq_comm, smul_eq_zero_iff_right (Nat.cast_ne_zero.2 d0.ne')] at this
    exact Fintype.linearIndependent_iff.1 a.ind g (funext fun i => Int.cast_injective (α := ℂ) (by
      simpa [AuxStruct54.AuxNs3719.aux_sym_4347] using congrFun this i)) j
  · have := aux_sym_6373 (w i) (aux_sym_7755 (n j))
    rw [e, ← cm, ← cm, smul_mulVec, mulVec_smul, (a.aux_sym_1126 i j k).1] at this
    replace this := congrArg (ψ *ᵥ ·) this
    simp only [mulVec_mulVec, l, one_mulVec, smul_zero, show aux_sym_7755 (0 : aux_sym_3583 D.n ℤ) = 0 from funext fun _ => Int.cast_zero,
      mulVec_zero] at this
    exact funext fun i => Int.cast_eq_zero.1 (congrFun this.symm i)
  · have := congrArg (ψ * ·) (aux_lem_7356 (aux_lem_7356 (w i) (w j)) (w k))
    simp only [← map_mul, smul_mul_smul_comm, (a.aux_sym_1126 i j k).2, smul_zero, map_zero, ← Matrix.mul_assoc, l, Matrix.mul_zero,
      Matrix.zero_mul, one_mul] at this
    exact Matrix.ext fun i j => Int.cast_eq_zero.1 (congrFun₂ this.symm i j)
  · obtain ⟨y, t⟩ := a.pos ((d : ℂ) • z) (fun j => by simpa using mul_nonneg d.cast_nonneg (p j)) _ (b.2.2.2.1 x m)
    obtain ⟨-, -, -, -, k, -⟩ := sl D a _ _ (aux_eq_lem_15017 s' s b).1 fun j => ⟨v j, trivial, aux_sym_6589 j⟩
    obtain ⟨y, m', rfl⟩ := (aux_eq_lem_15017 s' s b).2.le (k _ _ y ((aux_eq_lem_15017 s' s b).2.ge ⟨x, m, rfl⟩) t)
    exact ⟨y, (aux_sym_1026 s' s b m').1 (by rw [aux_sym_7014]; exact t)⟩
theorem aux_sym_216 (cn : auxDef_10560) (k : aux_sym_8323) (aux_sym_9570 : auxDef_4023) : ∃ u ∈ H.aux_sym_4913, (fun y => (u y)⁻¹) ∈ H.aux_sym_4913 ∧ ∀ x ∈ H.X, u x ≠ 0 ∧
    (∀ γ ∈ D.aux_sym_5807 3, ∀ γ', auxDef_4889 H.L H.y₀ γ' → aux_sym_3395 γ * φ = φ * aux_sym_3395 γ' → aux_sym_47 γ (aux_sym_4062 φ *ᵥ x) = aux_sym_4062 φ *ᵥ aux_sym_47 γ' x ∧
      u (aux_sym_47 γ' x) * D.aux_sym_9256 (aux_sym_364 D γ) (aux_sym_4062 φ *ᵥ x) = H.aux_sym_9256 (aux_sym_364 H γ') x ^ (D.n / H.n) * u x) ∧ ∀ (a : D.AuxNs3719) (a' : H.AuxNs3719) z z' y,
      (aux_sym_4062 φ).map ofReal *ᵥ a'.aux_sym_4347 z' = a.aux_sym_4347 z → (∀ j, 0 ≤ (z' j).im) → H.aux_sym_1065 (a'.aux_sym_4347 z') x y →
        u y * D.aux_sym_9256 (D.e2 (a.aux_sym_4347 z)) (aux_sym_4062 φ *ᵥ x) = H.aux_sym_9256 (H.e2 (a'.aux_sym_4347 z')) x ^ (D.n / H.n) * u x := by
  obtain ⟨h, -, un⟩ := aux_lem_30637 s' s b
  obtain ⟨u, u1, aux_sym_8753, aux_sym_10939⟩ := aux_decl_517 h cn k
  have aux_sym_1303 : ((1 : ℕ) : ℝ) * (D.n / H.n : ℕ) = (D.n / H.n : ℕ) := by simp
  refine ⟨u, u1, aux_sym_8753, fun x m => ⟨(aux_sym_10939 x m).1, fun γ g γ' g' e => ?_, fun a a' z z' y e p t => ?_⟩⟩
  · have a := ((aux_lem_8125 D 3).1 γ).1 g
    have i : aux_sym_7426 ℝ γ * aux_sym_4062 φ = aux_sym_4062 φ * aux_sym_7426 ℝ γ' := by rw [← aux_sym_6386, ← aux_sym_6386, ← aux_eq_lem_15563, e, aux_eq_lem_15563]
    obtain ⟨G, l⟩ := h.aux_sym_8370.lift cn rfl aux_sym_1303 (aux_decl_44 aux_sym_9570 s' b.2.1 b.2.2.1 g e fun _ => aux_sym_10665.Y.aux_mem_lem_833 g')
    obtain ⟨G', l'⟩ := (aux_lem_23592 (aux_sym_2952 aux_mem_lem_1225)).lift (a := 1) (b := 1) cn (by simp) (by simp)
      (aux_decl_44 (φ := 1) aux_sym_9570 s (by simp) (by simp) g (by simp) fun _ => aux_sym_10665.Y.aux_mem_lem_833 a.1)
    obtain rfl : G' = aux_sym_7426 ℝ γ := by simpa using l'.aux_sym_5892.1
    obtain rfl : G = aux_sym_7426 ℝ γ := sub_eq_zero.1 (un _ (fun T t => aux_eq_lem_11273 (l.cm T t) (l'.cm T t)) (by
      rw [Matrix.sub_mul, i]; exact sub_eq_zero.2 l.aux_sym_5892.1))
    have c := (aux_sym_10939 x m).2.2 _ (aux_sym_47 γ' x) (aux_lem_24750 l'.aux_sym_5026.1.1) (aux_decl_833 ⟨i, mulVec_zero _⟩ x ▸ aux_lem_4067 l'.aux_sym_5026.1 (h.mem x m))
    rw [aux_eq_lem_10805, aux_eq_lem_10805, ← add_zero (aux_sym_4062 φ *ᵥ x), c, add_zero]
    exact ⟨aux_sym_6373 i x, congrArg (· * _) ((pow_one _).symm.trans (add_zero (aux_sym_4062 φ *ᵥ x) ▸ l.j x m :))⟩
  · have r : ∀ (t : ℂ) y, H.aux_sym_1065 (a'.aux_sym_4347 (t • z')) x y → complexDef_122 D (D.e2 (a.aux_sym_4347 (t • z))) (aux_sym_4062 φ *ᵥ x + 0) (aux_sym_4062 φ *ᵥ y + 0) := fun t y k => by
      rw [add_zero, add_zero, eq_of_complex_lem_828, ← e, ← mulVec_smul, ← eq_of_complex_lem_828]; exact (aux_sym_1026 s' s b k.1).2 k
    have := h.aux_sym_8370.aux_decl_104 cn rfl aux_sym_1303 (G := fun t => D.e2 (a.aux_sym_4347 ((t : ℂ) • z))) (e ▸ complex_lem_26 a z :) (complex_lem_26 a' z') m fun t t0 =>
      ⟨aux_sym_10665.Y.of_complex_lem_42 (D := D) aux_lem_11768 a _, aux_sym_10665.Y.of_complex_lem_42 aux_lem_11768 a' _, (a'.pos ((t : ℂ) • z') (fun j => by
        simpa using mul_nonneg t0.1 (p j)) x m).imp fun y k => ⟨k, (aux_sym_10665.P.aux_eq_lem_1843 _).ge (r _ y k).1, (r _ y k).2⟩⟩
    have c := (aux_sym_10939 x m).2.2 _ y (aux_sym_10665.Y.of_complex_lem_42 aux_lem_11768 a _) (r 1 y ((one_smul ℂ z').symm ▸ t))
    rw [ofReal_one, pow_one] at this
    simpa only [one_smul, add_zero] using c.trans (congrArg (· * _) this)
omit s' s b in
theorem complex_ne_zero_of_matrix_lem_10 (cn : auxDef_10560) (k : aux_sym_8323) (aux_sym_9570 : auxDef_4023) (red : auxDef_12687) (aux_sym_7538 : F.auxDef_3095) (h_step_5116 : aux_sym_10665.subalgebraComplexDef_3) (bp : aux_sym_10665.auxDef_6114) (sl : aux_sym_10665.complexEventuallyNhdsDef_4) (aux_sym_6249 : aux_sym_10665.aux_sym_4547)
    (fg : auxDef_7921) (aux_sym_6000 : detDef_14) (D H : AuxStruct54) (φ : Matrix (Fin D.n) (Fin H.n) ℚ) (N X : ℕ) (s : auxDef_194 D) (s' : auxDef_194 H) (b : aux_sym_8415 H D φ N X) :
    ∃ j : aux_sym_3583 H.n ℝ → ℂ, (∀ y ∈ H.X, j y ≠ 0) ∧ H.aux_sym_8435 j ∧ (∀ M M' w f, 3 ∣ M → (∀ γ' ∈ H.aux_sym_5807 M', ∃ γ ∈ D.aux_sym_5807 M, aux_sym_3395 γ * φ = φ * aux_sym_3395 γ') →
      D.AuxStruct153 M w f → H.AuxStruct153 M' (D.n / H.n * w) fun y => j y ^ w * f (aux_sym_816 φ y)) ∧ ∀ M w r (z : aux_sym_3583 D.n ℝ → Fin r → ℂ) Δ M' k f,
        AuxNs79 D M w z Δ → 0 < M' → H.AuxStruct153 M' (D.n / H.n * w * k) f → Int H.X Set.univ k f fun y => j y ^ w • z (aux_sym_816 φ y) := by
  obtain ⟨h, e0, -⟩ := aux_lem_30637 s' s b
  obtain ⟨u, u1, ⟨-, aux_sym_9538, aux_sym_1945, aux_sym_8753⟩, aux_sym_10939⟩ := aux_sym_216 s' s b cn k aux_sym_9570
  generalize D.n / H.n = e at *
  have lm : ∀ {M M' γ}, M ∣ M' → γ ∈ D.aux_sym_5807 M' → γ ∈ D.aux_sym_5807 M := fun d => by
    apply Subgroup.closure_mono fun γ h => ?_
    exact ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 d).trans (h.2 i j)⟩
  have law : ∀ M w f, 3 ∣ M → D.AuxStruct153 M w f → ∀ γ ∈ D.aux_sym_5807 M, ∀ M', ∀ γ' ∈ H.aux_sym_5807 M', aux_sym_3395 γ * φ = φ * aux_sym_3395 γ' → ∀ y ∈ H.X,
      u (aux_sym_47 γ' y) ^ w * f (aux_sym_4062 φ *ᵥ aux_sym_47 γ' y) = H.aux_sym_9256 (aux_sym_364 H γ') y ^ (e * w) * (u y ^ w * f (aux_sym_4062 φ *ᵥ y)) := fun M w f d a γ g M' γ' g' t y m => by
    obtain ⟨p, r⟩ := (aux_sym_10939 y m).2.1 γ (lm d g) γ' (((aux_lem_8125 H M').1 _).1 g').1 t
    rw [← p, a.2 γ g (aux_sym_4062 φ *ᵥ y) (b.2.2.2.1 y m), pow_mul, ← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow, ← r]; rfl
  have aux_sym_4243 : ∀ M M' w f, 3 ∣ M → (∀ γ' ∈ H.aux_sym_5807 M', ∃ γ ∈ D.aux_sym_5807 M, aux_sym_3395 γ * φ = φ * aux_sym_3395 γ') → D.AuxStruct153 M w f →
      H.AuxStruct153 M' (e * w) fun y => u y ^ w * f (aux_sym_816 φ y) := fun M M' w f d l a => ⟨aux_sym_10665.P.aux_sym_9876 ((aux_sym_10665.P.aux_sym_10006 H).mul_mem (pow_mem u1 w)
        (h.aux_sym_4913 k a.1)) fun y _ => by simp [aux_sym_816, aux_sym_4062], fun γ' g' y m => let ⟨γ, g, t⟩ := l γ' g'; law M w f d a γ g M' γ' g' t y m⟩
  refine ⟨u, fun y m => (aux_sym_10939 y m).1, u1.1, aux_sym_4243, fun M w r z Δ M' k f E M0 F => ?_⟩
  obtain ⟨-, aux_sym_1090, aux_sym_7414, aux_sym_6643, -⟩ := E.pos
  obtain ⟨c, aux_sym_6000⟩ := aux_sym_6000 D.n
  obtain ⟨q, q0, -, aux_sym_6000⟩ := aux_sym_6000 D H φ (N + X + (aux_sym_9261 H.L ℤ).det.natAbs) le_rfl s s' ⟨aux_sym_7990.aux_lem_9774 b.1 (by omega), b.2.1, b.2.2.1,
    b.2.2.2.1, b.2.2.2.2.1.trans (by omega), b.2.2.2.2.2⟩ (by rw [Int.abs_eq_natAbs]; omega)
  refine (fg H _ _ (e * w) _ _ s' (aux_sym_7733.aux_sym_5190 (mul_pos aux_sym_1090 q0) (aux_sym_7414.mul_right q)) (mul_pos e0 aux_sym_6643) (fun i => AuxNs5161.aux_iff_lem_1079.2 (aux_sym_4243 M _ w _ aux_sym_7414
    (fun γ' g => (aux_sym_6000 M γ' g).imp fun _ p => ⟨lm (dvd_mul_left _ _) p.1, p.2⟩) (E.aux_sym_4243 i))) fun k f F => ?_).2 _ _ k f
      (aux_sym_7733.aux_sym_5190 (mul_pos three_pos M0) (dvd_mul_right _ _)) (AuxNs5161.aux_iff_lem_1079.2 (aux_sym_7188.K.aux_lem_14267 F (dvd_mul_left _ _)))
  obtain ⟨K, K0, hK⟩ := aux_decl_284 s' b.2.1 b.2.2.1
  obtain ⟨n, ws⟩ := aux_eq_lem_15017 s' s b
  obtain ⟨𝒞, f1, f2, aux_sym_2616⟩ := aux_sym_10665.Y.aux_lt_lem_274 red aux_sym_7538 cn h_step_5116 bp D (M * K) _ _ (mul_pos aux_sym_1090 K0) n
  rw [ws] at f2 aux_sym_2616
  have key : ∀ a ∈ 𝒞, ∃ C : ℝ, ∀ y ∈ H.X, aux_sym_4062 φ *ᵥ y ∈ a.set → ‖f y‖ ≤ C * ‖u y ^ w • z (aux_sym_4062 φ *ᵥ y)‖ ^ k := fun a ha => by
    obtain ⟨a1, a2, k₀, G, aux_sym_5270, aux_sym_10825, ε, ε0, G2⟩ := aux_sym_2616 a ha
    obtain ⟨a', ζ, p⟩ := pull s' s b sl a a2
    have c1 : IsCompact ((aux_sym_4062 φ).mulVec ⁻¹' a.K) := (LinearMap.isClosedEmbedding_of_injective (f := (aux_sym_4062 φ).mulVecLin)
      (LinearMap.ker_eq_bot.2 h.inj)).isCompact_preimage a.aux_sym_1588.1
    have c2 : (aux_sym_4062 φ).mulVec ⁻¹' a.K ⊆ H.X := fun x m => let ⟨y, t, r⟩ := a1 m; h.inj r ▸ t
    obtain ⟨η, aux_sym_5940, O, -, aux_sym_3143, -, aux_sym_1772⟩ := aux_sym_6249 H 3 a' _ three_pos c1 c2
    obtain ⟨Θ, t1, t2, -⟩ := aux_sym_1772 _ f F
    obtain ⟨T, hT⟩ := ((isCompact_closedBall 0 1).prod (c1.image_of_continuousOn (((aux_lem_6194 H).1 _ aux_sym_4150).1.mono
      c2))).exists_bound_of_continuousOn (t1.continuousOn.mono (Set.prod_mono (Metric.closedBall_subset_ball
        (Real.one_lt_exp_iff.2 (by positivity))) aux_sym_3143))
    obtain ⟨R, hR⟩ := c1.isBounded.exists_norm_le
    obtain ⟨C, hC⟩ := aux_le_lem_1097 (E.int _ k₀ _ (mul_pos aux_sym_1090 K0) (aux_sym_7188.K.aux_sym_7250 aux_sym_10825 w))
    refine ⟨|T| * ((|aux_sym_9538| * (1 + |R|) ^ aux_sym_1945) ^ w * (1 + |C| / ε ^ w)) ^ k, fun y m ⟨t, t0, x, x1, tr⟩ => ?_⟩
    obtain ⟨x, aux_sym_9368, rfl⟩ := a1 x1
    have i0 : ∀ j, 0 ≤ (I * t j).im := fun j => by simpa using t0 j
    obtain ⟨p1, p2⟩ := p fun j => I * t j
    have aux_sym_1141 := (aux_sym_1026 s' s b m).1 (p1 ▸ tr :)
    have aux_sym_8407 := G2 _ x1 _ _ i0 tr
    have aux_sym_6691 := congrArg norm ((div_eq_iff (aux_sym_10939 x aux_sym_9368).1).2 ((aux_sym_10939 x aux_sym_9368).2.2 a a' _ _ y p1 (p2 i0) aux_sym_1141))
    have aux_sym_5404 : ‖(u x)⁻¹‖ ≤ |aux_sym_9538| * (1 + |R|) ^ aux_sym_1945 := (aux_sym_8753 x aux_sym_9368).trans (by
      gcongr
      exacts [le_abs_self _, (hR x x1).trans (le_abs_self R)])
    have aux_sym_9087 := hC _ tr.1
    rw [← t2 x aux_sym_9368 (aux_sym_3143 ⟨x, x1, rfl⟩) _ y (fun j => (neg_lt_zero.2 aux_sym_5940).trans_le (p2 i0 j)) aux_sym_1141, norm_mul, pow_mul, pow_mul, norm_pow,
      norm_pow, ← aux_sym_6691, div_eq_mul_inv, norm_mul, norm_mul, mul_assoc |T|, ← mul_pow, norm_smul, norm_pow]
    have aux_sym_9461 := norm_nonneg (D.aux_sym_9256 (D.e2 (a.aux_sym_4347 fun j => I * t j)) (aux_sym_4062 φ *ᵥ x))
    generalize ‖D.aux_sym_9256 _ _‖ = J at aux_sym_8407 aux_sym_9461 ⊢
    have aux_sym_7089 : J ^ w ≤ (1 + |C| / ε ^ w) * ‖z (aux_sym_4062 φ *ᵥ y)‖ := le_of_pow_le_pow_left₀ aux_sym_5270.ne' (by positivity) (by
      rw [mul_pow, pow_right_comm]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀
        (le_add_of_nonneg_right (by positivity)) aux_sym_5270.ne')) (by positivity))
      rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity), ← mul_pow]
      exact (pow_le_pow_left₀ (by positivity) aux_sym_8407 w).trans ((norm_pow _ _).ge.trans (aux_sym_9087.trans (by gcongr; exact le_abs_self C))))
    refine mul_le_mul ((hT _ ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_), x, x1, rfl⟩).trans
      (le_abs_self T)) (pow_le_pow_left₀ (by positivity) ?_ k) (by positivity) (abs_nonneg T)
    · dsimp only
      rw [aux_sym_9078.ex, norm_exp, Real.exp_le_one_iff, show (2 * (3 : ℕ) : ℂ) = (6 : ℝ) by norm_num]
      simpa using mul_nonneg Real.two_pi_pos.le (div_nonneg (p2 i0 j) (by norm_num : (0 : ℝ) ≤ 6))
    · rw [mul_pow, mul_pow]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left aux_sym_7089 (by positivity)) (pow_le_pow_left₀ (norm_nonneg _) aux_sym_5404 w) (by positivity)
        (by positivity)).trans_eq (by ring)
  choose! C hC using key
  obtain ⟨B, hB⟩ := (f1.image C).bddAbove
  refine ⟨B, fun y m => ?_⟩
  obtain ⟨γ, g, st, a, ha, t⟩ := f2 _ ⟨y, m, rfl⟩
  obtain ⟨γ', g', l⟩ := hK γ (lm (dvd_mul_left _ _) g) st
  have i := (((aux_lem_8125 H 3).1 _).1 g').1
  have := (hC a ha _ (aux_sym_10665.Y.aux_mem_lem_833 i m) (((aux_sym_10939 y m).2.1 γ (lm (aux_sym_7414.mul_right K) g) γ' i l).1 ▸ t)).trans
    (mul_le_mul_of_nonneg_right (hB ⟨a, ha, rfl⟩) (by positivity))
  rw [F.2 γ' g' y m, show u _ ^ w • z _ = H.aux_sym_9256 (aux_sym_364 H γ') y ^ (e * w) • u y ^ w • z (aux_sym_4062 φ *ᵥ y) from funext fun j =>
    law M w _ aux_sym_7414 (E.aux_sym_4243 j) γ (lm (dvd_mul_right _ _) g) 3 γ' g' l y m, norm_smul, mul_pow, mul_left_comm, norm_mul, pow_mul,
    norm_pow] at this
  exact le_of_mul_le_mul_left this (pow_pos (norm_pos_iff.2 (pow_ne_zero _ (aux_sym_10665.P.aux_sym_8275 cn i m).1)) k)
omit s' s b
variable (cn : auxDef_10560) (k : aux_sym_8323) (aux_sym_9570 : auxDef_4023) (red : auxDef_12687) (aux_sym_7538 : F.auxDef_3095) (h_step_5116 : aux_sym_10665.subalgebraComplexDef_3) (bp : aux_sym_10665.auxDef_6114) (sl : aux_sym_10665.complexEventuallyNhdsDef_4) (aux_sym_6249 : aux_sym_10665.aux_sym_4547)
  (fg : auxDef_7921) (aux_sym_6000 : detDef_14)
include cn k aux_sym_9570 red aux_sym_7538 h_step_5116 bp sl aux_sym_6249 fg aux_sym_6000
theorem aux_lem_4864 : complexDef_533 := fun D H φ N X s s' b => (complex_ne_zero_of_matrix_lem_10 cn k aux_sym_9570 red aux_sym_7538 h_step_5116 bp sl aux_sym_6249 fg aux_sym_6000 D H φ N X s s' b).imp fun _ => And.right
theorem aux_sym_9767 : auxDef_8147 := fun n => (aux_sym_6000 n).imp fun _ l D H φ N a s s' b d => by
  obtain ⟨q, q0, aux_sym_1323, t⟩ := l D H φ N a s s' b d
  obtain ⟨j, aux_sym_7167, aux_sym_4350, aux_sym_725, aux_sym_5151⟩ := complex_ne_zero_of_matrix_lem_10 cn k aux_sym_9570 red aux_sym_7538 h_step_5116 bp sl aux_sym_6249 fg aux_sym_6000 D H φ N N s s' b
  exact ⟨q, j, q0, aux_sym_1323, aux_sym_4350, aux_sym_7167, fun M w f F => aux_sym_725 _ _ w f (dvd_mul_right 3 M) (t M) (aux_sym_7188.K.aux_lem_14267 F (dvd_mul_left _ _)), aux_sym_5151⟩
end aux_sym_6671.aux_sym_6529.aux_sym_6270
