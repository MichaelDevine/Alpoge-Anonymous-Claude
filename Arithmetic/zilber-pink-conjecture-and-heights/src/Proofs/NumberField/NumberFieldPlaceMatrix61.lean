import Proofs.Polynomial.PolyMatrixSubmodule23

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929.aux_sym_4990
open Matrix NumberField
open E (AuxStruct297)
open W (auxDef_194 aux_sym_8415)
open aux_sym_10278 (aux_sym_9701)

def numberFieldMatrixDetDef_18 : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (D : AuxStruct54) (ε : aux_sym_5046 D.n F), auxDef_194 D → ε ∈ aux_sym_5619 D.L F →
  ε * ε = ε → ε ≠ 0 → (∀ X ∈ aux_sym_5619 D.L F, ∃ t : F, ε * X = t • ε) → ∃ (D₁ : AuxStruct54) (P : Matrix (Fin D.n) (Fin D₁.n) F)
    (ι : Matrix (Fin D₁.n) (Fin D.n) ℤ) (m : ℕ) (O : Fin m → aux_sym_5046 D₁.n ℤ) (X : Fin m → Matrix (Fin D.n) (Fin D₁.n) ℤ),
    (auxDef_194 D₁ ∧ D₁.n ≤ D.n * Module.finrank ℚ F ∧ aux_sym_8415 D D₁ (aux_sym_7081 ℚ ι) 1 (aux_sym_9261 D₁.L ℤ).det.natAbs ∧
      (aux_sym_9261 D₁.L ℤ).det.natAbs ≤ ((discr F).natAbs * (aux_sym_9261 D.L ℤ).det.natAbs) ^ D₁.n ∧
      ∀ ω ∈ W.auxDef_2239 D, ∃ ω' ∈ W.auxDef_2239 D₁, aux_sym_7081 ℚ ι * ω = ω' * aux_sym_7081 ℚ ι) ∧ (∑ i, O i * ι * X i = 1 ∧ ∀ i, E.auxDef_2239 D₁ ⊤ (O i)) ∧
    ε * P = P ∧ P * aux_sym_7081 F ι = ε ∧ (∀ y, P * ad D₁.L F y = ad D.L F (P *ᵥ y) * P) ∧
    (∀ f : F, ∃ ω ∈ aux_sym_5619 D₁.L ℚ, P * ω.map (Rat.cast : ℚ → F) = f • P) ∧
    aux_sym_9261 D₁.L ℂ = ∑ τ : F →+* ℂ, (Pᵀ * aux_sym_9261 D.L F * P).map τ ∧ ∀ i k, IsIntegral ℤ ((discr F : F) * (aux_sym_9261 D.L F * P) i k)

section
variable {n m : ℕ} {K a : Type} [Field K]
theorem aux_lem_7641 {T : aux_sym_5046 n K} (h : T.det ≠ 0) {A B : Matrix (Fin n) a K} (e : T * A = T * B) : A = B := by
  rw [← T.nonsing_inv_mul_cancel_left A h.isUnit, e, T.nonsing_inv_mul_cancel_left B h.isUnit]
theorem eq_of_matrix_det_lem_64 {T : aux_sym_5046 n K} {S : aux_sym_5046 m K} (h : S.det ≠ 0) {P : Matrix (Fin n) (Fin m) K} {J : Matrix (Fin m) (Fin n) K}
    (e : S * J = Pᵀ * T) {A A' : aux_sym_5046 m K} {B B' : aux_sym_5046 n K} (p : P * A = B * P) (r : Aᵀ * S = S * A') (s : Bᵀ * T = T * B') :
    A' * J = J * B' := aux_lem_7641 h <| by
  rw [← Matrix.mul_assoc, ← r, Matrix.mul_assoc, e, ← Matrix.mul_assoc, ← transpose_mul, p, transpose_mul, Matrix.mul_assoc, s,
    ← Matrix.mul_assoc, ← e, Matrix.mul_assoc]
theorem of_matrix_complex_lem_110 {b : Type} {d q : ℕ} (h : d ∣ q) {A : Matrix a b ℂ} (z : AuxNs5577 d A) : AuxNs5577 q A := fun i j => by
  obtain ⟨k, rfl⟩ := h
  rw [mul_comm, Nat.cast_mul, mul_smul]; exact (isIntegral_natCast k).mul (z i j)
theorem of_matrix_complex_lem_121 {b : Type} {d : ℤ} {A : Matrix a b ℂ} (z : ∀ i j, IsIntegral ℤ (d * A i j)) : AuxNs5577 d.natAbs A := fun i j => by
  change IsIntegral ℤ ((d.natAbs : ℂ) * A i j)
  rw [← Int.cast_natCast, Int.natCast_natAbs]
  rcases abs_choice d with h | h <;> rw [h]
  exacts [z i j, by simpa using (z i j).neg]
theorem det_of_matrix_complex_lem_4 {L : MatrixSumStruct n} {A : Matrix (Fin n) a ℂ} {d : ℤ} (z : ∀ i j, IsIntegral ℤ (d * (aux_sym_9261 L ℂ * A) i j)) :
    AuxNs5577 ((aux_sym_9261 L ℤ).det * d).natAbs A := of_matrix_complex_lem_121 fun i j => by
  have : (aux_sym_9261 L ℂ).adjugate * (aux_sym_9261 L ℂ * A) = (((aux_sym_9261 L ℤ).det : ℤ) : ℂ) • A := by
    rw [← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul, Int.cast_det]; rfl
  rw [Int.cast_mul, mul_comm _ (d : ℂ), mul_assoc, ← smul_eq_mul _ (A i j), ← Matrix.smul_apply, ← this, Matrix.mul_apply, Finset.mul_sum]
  refine IsIntegral.sum _ fun k _ => ?_
  rw [mul_left_comm]
  refine IsIntegral.mul ?_ (z k j)
  rw [← aux_eq_lem_5615 (Int.castRingHom ℂ), ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]; exact isIntegral_intCast _
theorem aux_lem_28480 [CharZero K] (D : AuxStruct54) {X Y : aux_sym_5046 D.n K} (h : X ∈ aux_sym_5619 D.L K) (h' : Y ∈ aux_sym_5619 D.L K) : X * Y = Y * X :=
  aux_eq_lem_4159 fun x => aux_sym_6671.L.aux_injective_lem_139 D.mem (by rw [← mulVec_mulVec, ← mulVec_mulVec, aux_eq_lem_1350 h, aux_eq_lem_1350 h' x, h' x, aux_eq_lem_1350 h', h' (X *ᵥ x), aux_eq_lem_1350 h, mul_assoc])
theorem of_ring_hom_lem_126 {K' : Type} [Field K'] (f : K →+* K') {L : MatrixSumStruct n} {L' : MatrixSumStruct m} {P : Matrix (Fin n) (Fin m) K}
    (h : ∀ y, P * ad L' K y = ad L K (P *ᵥ y) * P) : ∀ y, P.map f * ad L' K' y = ad L K' (P.map f *ᵥ y) * P.map f :=
  aux_sym_378 _ (by simp [aux_sym_6671.L.aux_eq_zero_lem_1359]) (fun x y p q => by
    rw [mulVec_add, aux_sym_6671.L.aux_sym_5935, aux_sym_6671.L.aux_sym_5935, Matrix.mul_add, Matrix.add_mul, p, q]) fun i t => by
  rw [mulVec_smul, aux_sym_6671.L.aux_sym_8511, aux_sym_6671.L.aux_sym_8511, Matrix.mul_smul, Matrix.smul_mul, ← aux_eq_lem_2765 f, ← aux_sym_192, ← aux_decl_282, ← aux_decl_282, ← aux_decl_370, ← aux_decl_370, h]
end

theorem aux_lem_1644 (hA : aux_sym_9078.F.auxDef_11238) (hB : numberFieldMatrixDetDef_18) : numberFieldFinrankComplexDef_4 := by
  classical
  refine fun D h_step_31792 f => ⟨((aux_sym_9261 D.L ℤ).det.natAbs + 1) * (D.n * f + 1), fun F _ ε tr hf aux_sym_9429 id ε0 hε sc => ?_⟩
  choose x hx using fun φ : F →+* ℂ => (hA F.toSubfield (Module.finBasis ℚ F).equivFun.injective.countable).1 φ
  haveI : IsTotallyReal F := ⟨fun v => InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 (RingHom.ext fun z =>
    (tr.2 _ (hx v.embedding z ▸ (tr.2 z z.2 _).1) (.refl ℂ)).2))⟩
  obtain ⟨ε, rfl⟩ : ∃ ε₀ : aux_sym_5046 D.n F, ε₀.map (algebraMap F ℂ) = ε := ⟨of fun i j => ⟨_, aux_sym_9429 i j⟩, rfl⟩
  obtain ⟨D₁, P, ι, m, O, X, ⟨s1, n1, aux_sym_10091, dt, ci⟩, one, e1, e2, aux_sym_2211, om, kl, aux_sym_9054⟩ := hB F D ε h_step_31792
    (fun y => aux_sym_5879 (algebraMap F ℂ) (by rw [aux_decl_370, aux_decl_370, aux_decl_282, hε])) (aux_sym_5879 (algebraMap F ℂ) (by rw [aux_decl_370, id])) (fun z => ε0 (by rw [z, aux_lem_419]))
    fun Y y => by
      obtain ⟨z, e⟩ := sc _ (aux_lem_18597 (algebraMap F ℂ) y)
      obtain ⟨i, hi⟩ := Function.ne_iff.1 ε0
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hi
      rw [← aux_decl_370] at e
      have : algebraMap F ℂ ((ε * Y) i j / ε i j) = z := by
        rw [map_div₀]; exact (div_eq_iff hj).2 (congrFun (congrFun e i) j)
      exact ⟨(ε * Y) i j / ε i j, aux_sym_5879 (algebraMap F ℂ) (e.trans (Matrix.ext fun a b => by
        rw [← this]; exact (map_mul (algebraMap F ℂ) _ _).symm))⟩
  have aux_sym_5336 : (aux_sym_9261 D₁.L ℂ).det ≠ 0 := aux_sym_6671.L.det_ne_zero_lem_7 D₁.mem
  obtain ⟨J, h_step_56065, h_step_38518⟩ : ∃ J, matrixComplexDef_135 F J ∧ aux_sym_9261 D₁.L ℂ * J = (P.map (algebraMap F ℂ))ᵀ * aux_sym_9261 D.L ℂ :=
    ⟨((aux_sym_9261 D₁.L F)⁻¹ * (Pᵀ * aux_sym_9261 D.L F)).map (algebraMap F ℂ), fun i j => Subtype.prop _, by
      rw [← aux_eq_lem_5615 (algebraMap F ℂ), ← aux_decl_370, mul_nonsing_inv_cancel_left _ _ (aux_sym_6671.L.det_ne_zero_lem_7 D₁.mem).isUnit, aux_decl_370, aux_eq_lem_5615]; rfl⟩
  have h_step_20903 : matrixComplexDef_135 F (P.map (algebraMap F ℂ)) := fun i j => Subtype.prop _
  have S : ∑ σ ∈ Finset.univ.image x, (J * P.map (algebraMap F ℂ)).map σ = 1 := aux_lem_7641 aux_sym_5336 <| by
    rw [Finset.sum_image fun a _ b _ e => RingHom.ext fun z => by rw [← hx, ← hx, e], mul_one, Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun τ _ => ?_) kl.symm
    rw [← aux_eq_lem_5615 (x τ), ← aux_decl_370, ← Matrix.mul_assoc, h_step_38518, ← aux_eq_lem_5615 (algebraMap F ℂ), ← transpose_map, ← aux_decl_370, ← aux_decl_370]
    exact Matrix.ext fun i j => hx τ _
  have U (σ : aux_sym_5908) : ∃! τ, τ ∈ Finset.univ.image x ∧ aux_sym_9214 F σ τ := ⟨x ((σ : ℂ →+* ℂ).comp (algebraMap F ℂ)),
    ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), fun z m => (hx ((σ : ℂ →+* ℂ).comp (algebraMap F ℂ)) ⟨z, m⟩).symm⟩, fun τ ⟨p, r⟩ => by
      obtain ⟨φ, -, rfl⟩ := Finset.mem_image.1 p
      exact congrArg x (RingHom.ext fun z => (hx φ z).symm.trans (r z z.2).symm)⟩
  have aux_sym_10016 : ∀ i k, IsIntegral ℤ ((discr F : ℂ) * (aux_sym_9261 D.L ℂ * P.map (algebraMap F ℂ)) i k) := fun i k => by
    rw [← aux_eq_lem_5615 (algebraMap F ℂ), ← aux_decl_370, ← map_intCast (algebraMap F ℂ), map_apply, ← map_mul]
    exact (aux_sym_9054 i k).map (algebraMap F ℂ).toIntAlgHom
  have aux_sym_2487 (z) (m : z ∈ F) : ∃ ω ∈ aux_sym_5619 D₁.L ℚ, P.map (algebraMap F ℂ) * aux_sym_9701 ω = z • P.map (algebraMap F ℂ) :=
    (om ⟨z, m⟩).imp fun ω h => ⟨h.1, by
      rw [show aux_sym_9701 ω = (ω.map (Rat.cast : ℚ → F)).map (algebraMap F ℂ) from Matrix.ext fun _ _ => (map_ratCast (algebraMap F ℂ) _).symm, ← aux_decl_370, h.2]; rfl⟩
  replace aux_sym_2211 := of_ring_hom_lem_126 (algebraMap F ℂ) aux_sym_2211
  replace e1 := (aux_decl_370 (algebraMap F ℂ) _ _).symm.trans (congrArg (Matrix.map · (algebraMap F ℂ)) e1)
  replace e2 : P.map (algebraMap F ℂ) * aux_sym_7081 ℂ ι = ε.map (algebraMap F ℂ) := by
    rw [← e2, aux_decl_370]; exact congrArg _ (Matrix.ext fun _ _ => (map_intCast (algebraMap F ℂ) _).symm)
  generalize P.map (algebraMap F ℂ) = J' at *
  generalize ε.map (algebraMap F ℂ) = ε' at *
  have aux_sym_641 : J * ε' = J := (eq_of_matrix_det_lem_64 aux_sym_5336 h_step_38518 (A := 1) (A' := 1) (by rw [e1, Matrix.mul_one]) (by simp) (aux_eq_lem_10577 hε)).symm.trans J.one_mul
  have ja (y) : ad D₁.L ℂ y * J = J * ad D.L ℂ (J' *ᵥ y) := by
    simpa using eq_of_matrix_det_lem_64 aux_sym_5336 h_step_38518 (aux_sym_2211 y) ((aux_sym_6671.L.aux_eq_lem_351 y).trans (mul_neg _ _).symm) ((aux_sym_6671.L.aux_eq_lem_351 _).trans (mul_neg _ _).symm)
  have or (σ : aux_sym_5908) (n : ¬ aux_sym_9214 F σ (.refl ℂ)) : J' * J.map σ = 0 := by
    obtain ⟨z, n⟩ := not_forall.1 n
    obtain ⟨m, n⟩ := Classical.not_imp.1 n
    obtain ⟨ω, c, e⟩ := aux_sym_2487 z m
    have p : aux_sym_9701 ω * J = z • J := by
      simpa using eq_of_matrix_det_lem_64 aux_sym_5336 h_step_38518 (A := aux_sym_9701 ω) (A' := aux_sym_9701 ω) (B := z • 1) (B' := z • 1) (by simpa using e) (aux_eq_lem_10577 (aux_lem_18597 (Rat.castHom ℂ) c)) (by simp)
    have p' : aux_sym_9701 ω * J.map σ = σ z • J.map σ := by
      rw [← eq_of_matrix_lem_109 σ, ← aux_decl_370, p]; exact Matrix.ext fun _ _ => map_mul σ _ _
    refine (smul_eq_zero_iff_right (sub_ne_zero.2 n)).1 ?_
    rw [sub_smul, ← Matrix.mul_smul, ← p', ← Matrix.mul_assoc, e, Matrix.smul_mul]; exact sub_self _
  have aux_sym_4775 : J' * J = ε' := by
    obtain ⟨τ, ⟨p, r⟩, u⟩ := U (.refl ℂ)
    have := congrArg (J' * · * aux_sym_7081 ℂ ι) S
    simp only [Matrix.mul_sum, Matrix.mul_one] at this
    rw [Finset.sum_eq_single_of_mem τ p fun μ p' n => by
      rw [aux_decl_370, ← Matrix.mul_assoc, or μ fun e => n (u μ ⟨p', aux_lem_13730 e⟩), Matrix.zero_mul], ← eq_of_matrix_complex_lem_172 (aux_lem_18471 h_step_56065 h_step_20903) r] at this
    change J' * (J * J') * _ = _ at this
    rwa [Matrix.mul_assoc, Matrix.mul_assoc, e2, aux_sym_641] at this
  have aux_sym_7980 : J * J' ∈ aux_sym_5619 D₁.L ℂ := fun y => by rw [Matrix.mul_assoc, aux_sym_2211, ← Matrix.mul_assoc, ← ja, Matrix.mul_assoc]
  have aux_sym_725 : J * J' * J = J := by rw [Matrix.mul_assoc, aux_sym_4775, aux_sym_641]
  have a1 (y) : J' * ad D₁.L ℂ (J *ᵥ y) = ad D.L ℂ y * J' := by rw [aux_sym_2211, mulVec_mulVec, aux_sym_4775, aux_eq_lem_1350 hε, hε, Matrix.mul_assoc, e1]
  have a2 (y) : ad D₁.L ℂ (J *ᵥ y) * J = J * ad D.L ℂ y := by rw [ja, mulVec_mulVec, aux_sym_4775, aux_eq_lem_1350 hε, ← Matrix.mul_assoc, aux_sym_641]
  have z0 (D : AuxStruct54) : 0 < (aux_sym_9261 D.L ℤ).det.natAbs := Int.natAbs_pos.2 fun z => aux_sym_6671.L.det_ne_zero_lem_7 (R := ℚ) D.mem
    ((Int.cast_det (aux_sym_9261 D.L ℤ)).symm.trans (by rw [z, Int.cast_zero]))
  have p0 : 0 < (discr F).natAbs * (aux_sym_9261 D.L ℤ).det.natAbs := Nat.mul_pos (Int.natAbs_pos.2 (discr_ne_zero F)) (z0 D)
  replace n1 : D₁.n + 1 ≤ D.n * f + 1 := Nat.succ_le_succ (n1.trans (Nat.mul_le_mul_left _ (by convert hf)))
  refine ⟨D₁, (aux_sym_9261 D₁.L ℤ).det.natAbs * ((discr F).natAbs * (aux_sym_9261 D.L ℤ).det.natAbs),
    (Nat.le_succ _).trans (n1.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))), (Nat.mul_le_mul_right _ dt).trans ?_,
    ⟨⟨ι, J, J', m, O, X, _, ⟨s1, Nat.mul_pos (z0 D₁) p0, ⟨aux_sym_10091.1, aux_sym_10091.2.1, aux_sym_10091.2.2.1, aux_sym_10091.2.2.2.1, aux_sym_10091.2.2.2.2.1.trans
      (Int.ofNat_le.2 (Nat.le_mul_of_pos_right _ p0)), aux_sym_10091.2.2.2.2.2⟩, Int.natAbs_dvd_natAbs.1 (dvd_mul_right _ _), ci⟩, one,
      ⟨aux_sym_4775, aux_sym_641, e1, by rw [Matrix.mul_assoc, e2, aux_sym_641], aux_sym_7980, fun ω c => ?_, fun y => ?_⟩, h_step_56065, h_step_20903,
      of_matrix_complex_lem_110 ?_ (det_of_matrix_complex_lem_4 (L := D₁.L) (d := discr F) fun i j => ?_), of_matrix_complex_lem_110 ?_ (det_of_matrix_complex_lem_4 aux_sym_10016), fun σ => ⟨or σ, U σ⟩, S⟩⟩⟩
  · rw [← pow_succ, pow_mul, pow_succ' _ (aux_sym_9261 D.L ℤ).det.natAbs]
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.le_add_right _ 2) (Nat.lt_pow_self (by omega)).le) _).trans
      (Nat.pow_le_pow_right (by positivity) n1)
  · obtain ⟨z, e⟩ := sc (J' * ω * J) fun y => by
      rw [Matrix.mul_assoc, ← a2, ← Matrix.mul_assoc, Matrix.mul_assoc J', c, ← Matrix.mul_assoc, a1]
      simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e1] at e
    refine ⟨z, ?_⟩
    conv_lhs => rw [← aux_sym_725, ← Matrix.mul_assoc, aux_lem_28480 D₁ c aux_sym_7980, Matrix.mul_assoc J, Matrix.mul_assoc J, e, Matrix.mul_smul, aux_sym_641]
  · rw [Matrix.mul_assoc, ← a1, ← Matrix.mul_assoc, ← aux_eq_lem_1350 aux_sym_7980, mulVec_mulVec, aux_sym_725]
  · rw [Int.natAbs_mul, ← mul_assoc]; exact dvd_mul_right _ _
  · rw [h_step_38518, ← aux_sym_6671.L.aux_eq_lem_13520, ← transpose_mul]; exact aux_sym_10016 j i
  · rw [Int.natAbs_mul, mul_comm]; exact dvd_mul_left _ _
end aux_sym_6671.aux_sym_6929.aux_sym_4990
