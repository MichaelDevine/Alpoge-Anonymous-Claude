import Proofs.Matrix.MatrixSubmoduleLinIndepEq9

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2902.AuxNs2056
open Matrix aux_sym_2281.B
open aux_sym_9078 (AuxNs196 aux_sym_3628 aux_sym_6975 aux_sym_5458 aux_sym_2941 aux_sym_5808 aux_sym_822 aux_sym_345 toR AuxNs1940 AuxNs382 AuxNs459 aux_sym_1764)
variable {g n : ℕ} {b : Fin n → AuxNs196 g ℤ}
theorem aux_exists_lem_355 (inj : Function.Injective (aux_sym_74 ℤ b)) (sp : ∀ i, aux_sym_2941 (b i)) (aux_sym_625 : ∀ A, aux_sym_2941 A → ∃ a, aux_sym_74 ℤ b a = A) : ∃ L, AuxStruct24 L b := by
  choose c hc using fun i j => aux_sym_625 (b i * b j - b j * b i) (aux_lem_4959 (sp i) (sp j))
  have z : ∀ x, aux_sym_74 ℤ b x = ∑ i, x i • b i := fun _ => rfl
  have k : ∀ i x, aux_sym_74 ℤ b ((of fun k j => c i j k) *ᵥ x) = b i * aux_sym_74 ℤ b x - aux_sym_74 ℤ b x * b i := fun i x => by
    rw [show (of fun k j => c i j k) *ᵥ x = ∑ j, x j • c i j from funext fun k => by
      simp [mulVec, dotProduct, Finset.sum_apply, mul_comm], map_sum, z x, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hc, smul_sub, mul_smul_comm, smul_mul_assoc]
  refine ⟨⟨fun i => of fun k j => c i j k, fun i j k => congrFun (inj (a₁ := c i j) (a₂ := -c j i) (by
    rw [map_neg, hc, hc, neg_sub])) k, fun i j => aux_decl_794 fun x => inj ?_⟩, inj, sp, aux_sym_625, fun i j => (hc i j).symm⟩
  rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, map_sub, k, k, k, k, sum_mulVec, map_sum]
  simp only [smul_mulVec, map_smul, k, smul_sub, Finset.sum_sub_distrib, ← smul_mul_assoc, ← Finset.sum_mul, of_apply]
  simp only [smul_mul_assoc]
  simp only [← mul_smul_comm, ← Finset.mul_sum]
  rw [← z (c i j), hc]
  noncomm_ring
theorem aux_exists_lem_213 (l1 : AuxNs382) (aux_sym_3490 : aux_sym_1764) (pt : aux_sym_2281.auxDef_2992) (on : aux_sym_2281.auxDef_3747) {L : MatrixSumStruct n} (h : AuxStruct24 L b) : ∃ y m π, linearMapSumDef_7 ⟨n, L, y, m⟩ (aux_sym_74 ℚ b) π := by
  have p0 : ∀ τ, ∃ x, τ ∈ aux_sym_5808 g → aux_sym_822 τ = (2 : ℝ) • aux_sym_74 ℝ b x := fun τ => by
    by_cases t : τ ∈ aux_sym_5808 g
    · obtain ⟨x, hx⟩ := h.aux_eq_lem_4432 ((l1 g).1 τ t).2.1
      exact ⟨(2 : ℝ)⁻¹ • x, fun _ => by rw [map_smul, hx, smul_inv_smul₀ two_ne_zero]⟩
    · exact ⟨0, fun u => absurd u t⟩
  choose π hπ using p0
  obtain ⟨τ₀, t₀⟩ := (l1 g).2.2.2
  let c : aux_sym_2281.aux_sym_280 L (π τ₀) g 0 := ⟨fun i => aux_sym_345 (b i), Fin.elim0, Fin.elim0, τ₀,
    Fintype.linearIndependent_iff.2 fun x e => congrFun (h.aux_sym_9417 (R := ℚ) (a₁ := x) (a₂ := 0) (e.trans (map_zero _).symm)),
    fun i j => by
      have := congrArg (Int.castRingHom ℚ).mapMatrix (h.lie i j)
      rw [map_sub, map_mul, map_mul, map_sum] at this
      exact this.trans (Finset.sum_congr rfl fun k _ => (map_zsmul _ _ _).trans (Int.cast_smul_eq_zsmul ℚ _ _).symm),
    fun i => aux_lem_22712 (Int.castRingHom ℚ) (h.sp i), fun k => k.elim0, fun k => k.elim0, t₀, (((l1 g).1 _ t₀).2.2.2.2 _).2 (by
      rw [Fin.sum_univ_zero, add_zero, hπ _ t₀, aux_eq_lem_14167]; simp only [aux_eq_lem_16323])⟩
  have io : ∀ x, c.aux_sym_180 x = (2 : ℝ) • aux_sym_74 ℝ b x := fun x => by
    rw [aux_eq_lem_5116, sum_eq_lem_212, Fin.sum_univ_zero, add_zero, aux_eq_lem_11820, aux_eq_lem_14167]; simp only [c, aux_eq_lem_16323]
  have aux_sym_7136 : ∀ τ ∈ aux_sym_5808 g, c.aux_sym_9773 τ (π τ) := fun τ t => aux_lem_25057 c l1 t ((hπ τ t).trans (io _).symm)
  have o := aux_sym_7136 _ t₀
  have m : π τ₀ ∈ aux_sym_8060 L := open aux_sym_2281.MatrixTraceNs10 in
    ⟨aux_sym_8728 c (aux_eq_lem_8191 l1 o), .of_dotProduct_mulVec_pos (aux_sym_8293 aux_eq_lem_13520 (aux_eq_zero_lem_1453 _)) fun y aux_sym_3129 => by
      rw [star_trivial, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, trace_eq_lem_82, ← trace_neg, ← mul_neg]
      refine aux_lem_13115 (aux_lem_6438 l1 aux_sym_3490 o) ?_ fun e => aux_sym_3129 (h.aux_sym_9417 ((aux_lem_4078 (h.aux_sym_2041 y) fun u _ => ?_).trans (map_zero _).symm))
      · have a := aux_lem_19374 c y
        have b := aux_eq_lem_5760 c (aux_eq_lem_8191 l1 o) y
        change _ = _ * -ad L ℝ (aux_sym_5344 L _ *ᵥ y)
        generalize ad L ℝ (aux_sym_5344 L _ *ᵥ y) = E at *
        generalize aux_sym_5344 L _ = θ at *
        linear_combination (norm := noncomm_ring) aux_sym_6746 c ℝ * b - a * θ
      · obtain ⟨x, hx⟩ := h.aux_eq_lem_4432 (aux_lem_31940 u u)
        rw [← hx, ← h.aux_sym_1028, e, zero_mulVec, map_zero]⟩
  refine ⟨_, m, π, h.aux_sym_9417, fun A => ⟨h.aux_eq_lem_4432, fun ⟨x, e⟩ => e ▸ h.aux_sym_2041 x⟩,
    fun a => ⟨fun ⟨c, e⟩ => ⟨_, e ▸ (aux_eq_lem_10359 c).symm⟩, fun ⟨B, e⟩ => ?_⟩, h.aux_sym_1028,
    ⟨fun τ t => aux_sym_2281.MatrixTraceNs10.aux_mem_lem_903 pt m (aux_sym_7136 τ t), fun τ t τ' t' e => (l1 g).2.1 t t' (by rw [hπ τ t, hπ τ' t', e]), fun x hx => ?_⟩,
    fun τ t => (hπ τ t).trans (by simp only [aux_eq_lem_14652, toR, aux_eq_lem_16323]; rfl)⟩
  · obtain ⟨c, rfl⟩ := h.aux_sym_625 B (aux_lem_23106 (e ▸ h.aux_sym_2041 a))
    exact ⟨c, h.aux_sym_9417 (e.trans (aux_eq_lem_10359 c))⟩
  · obtain ⟨τ, o⟩ := on g n 0 L _ c m x hx
    exact ⟨τ, o.1.1, aux_injective_lem_323 c ((aux_sym_7136 τ o.1.1).2.symm.trans o.2)⟩
theorem aux_le_lem_8547 {A B : AuxNs196 g ℤ} {a c : ℕ} (h : ∀ p q, (A p q).natAbs ≤ a) (k : ∀ p q, (B p q).natAbs ≤ c) (p q) :
    ((A * B) p q).natAbs ≤ (g + g) * (a * c) := by
  rw [mul_apply]
  exact (Int.natAbs_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun r _ =>
    (Int.natAbs_mul _ _).trans_le (Nat.mul_le_mul (h p r) (k r q))).trans_eq (by simp))
theorem aux_le_lem_5202 (g : ℕ) : ∃ n ≤ (g + g) * (g + g), ∃ (L : MatrixSumStruct n) (b : Fin n → AuxNs196 g ℤ), AuxStruct24 L b ∧ (∀ i p q, (b i p q).natAbs ≤ g + g) ∧
    ∀ i k j, (L.c i k j).natAbs ≤ 2 * (g + g) ^ 4 := by
  classical
  have j := J_squared (Fin g) ℤ
  let e := Fintype.equivFin (Sym2 (aux_sym_6975 g))
  let S := fun x : Fin _ → ℤ => (of fun p q => x (e s(p, q)) : AuxNs196 g ℤ)
  let b := fun i => -(S (Pi.single i 1) * J (Fin g) ℤ)
  have r : ∀ x, aux_sym_74 ℤ b x = -(S x * J (Fin g) ℤ) := fun x => by
    rw [show S x = ∑ i, x i • S (Pi.single i 1) from Matrix.ext fun p q => by simp [S, Matrix.sum_apply, Pi.single_apply],
      Finset.sum_mul, ← Finset.sum_neg_distrib, show aux_sym_74 ℤ b x = ∑ i, x i • b i from rfl]
    simp only [b, smul_mul_assoc, smul_neg]
  have k : ∀ i, ∃ p q, ∀ x, x i = (aux_sym_74 ℤ b x * J (Fin g) ℤ) p q := e.surjective.forall.2 (Sym2.ind fun p q => ⟨p, q, fun x => by
    rw [r, neg_mul, mul_assoc, j, mul_neg, neg_neg, mul_one]; rfl⟩)
  obtain ⟨L, h⟩ := aux_exists_lem_355 (b := b) (fun x y u => funext fun i => let ⟨_, _, k⟩ := k i; by rw [k x, k y, u]) (fun i => by
    have s : (S (Pi.single i 1))ᵀ = S (Pi.single i 1) := Matrix.ext fun p q => congrArg (fun k => (Pi.single i 1 : _ → ℤ) (e k)) Sym2.eq_swap
    simp [b, aux_sym_2941, s, J_transpose, mul_assoc]) fun A a => by
      have s : (A * J (Fin g) ℤ)ᵀ = A * J (Fin g) ℤ := by
        rw [transpose_mul, J_transpose]
        rw [aux_sym_2941] at a
        linear_combination (norm := noncomm_ring) J (Fin g) ℤ * a * J (Fin g) ℤ - J (Fin g) ℤ * Aᵀ * j - j * (A * J (Fin g) ℤ)
      obtain ⟨x, u⟩ : ∃ x, S x = A * J (Fin g) ℤ := ⟨fun i => Sym2.lift ⟨A * J (Fin g) ℤ, fun p q => congrFun₂ s q p⟩ (e.symm i),
        Matrix.ext fun p q => congrArg (Sym2.lift _) (e.symm_apply_apply s(p, q))⟩
      exact ⟨x, by rw [r, u, mul_assoc, j, mul_neg, neg_neg, mul_one]⟩
  have u : ∀ p q, (J (Fin g) ℤ p q).natAbs ≤ 1 := by rintro (p | p) (q | q) <;> simp [J, one_apply] <;> split_ifs <;> simp
  have v : ∀ i p q, (b i p q).natAbs ≤ g + g := fun i p q => (Int.natAbs_neg _).trans_le ((aux_le_lem_8547 (a := 1) (fun p q => by
    simp only [S, of_apply, Pi.single_apply]; split_ifs <;> simp) u p q).trans_eq (mul_one _))
  refine ⟨_, (Fintype.card_le_of_surjective (fun p : aux_sym_6975 g × aux_sym_6975 g => s(p.1, p.2)) (Sym2.ind fun p q => ⟨(p, q), rfl⟩)).trans_eq (by simp),
    L, b, h, v, fun i l j => ?_⟩
  obtain ⟨p, q, k⟩ := k l
  rw [k fun l => L.c i l j, show aux_sym_74 ℤ b _ = _ from (h.lie i j).symm]
  exact (aux_le_lem_8547 (fun p q => (Int.natAbs_sub_le _ _).trans (add_le_add (aux_le_lem_8547 (v i) (v j) p q) (aux_le_lem_8547 (v j) (v i) p q))) u p q).trans_eq (by ring)
end aux_sym_6671.aux_sym_2902.AuxNs2056
