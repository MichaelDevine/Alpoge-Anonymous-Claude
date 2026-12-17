module
public import Proofs.Derivation.DerivationMvpolyMatrix47
public import Proofs.Localization.LocalizationAlgHomSubalgebraEq

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs2540

open MvPolynomial AuxNs60 Matrix aux_sym_5167.AuxNs256 AuxNs1443

def auxDef_75 {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : AuxNs4083 R K g}
    {k : Type} [Field k] {ρ : F.AuxNs353 k} {h : R} {T : Type} [CommRing T] [Algebra ρ.Red T]
    (P : AuxNs6725 ρ h T) (b : Fin g) (c : F.fld_219) : aux_sym_2624 (aux_decl_45 K h) F.coord :=
  letI := P.algebra
  P.aux_sym_3970.derivation_fld b (auxDef_6989 (aux_decl_45 K h) F.aux_sym_9665 F.origin c) *
    ((auxDef_6989 (aux_decl_45 K h) F.aux_sym_9665 F.origin c)⁻¹ : (aux_sym_2624 (aux_decl_45 K h) F.coord)ˣ)

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : AuxNs4083 R K g}

private theorem det_sum_eq_of_matrix_lem_16 {L : Type} [CommRing L] (M : Matrix (Fin g) (Fin g) L) (a : Fin g)
    (x : Fin g → L) : (M.updateRow a x).det = ∑ j, x j * (M.updateRow a (Pi.single j 1)).det := by
  rw [det_eq_sum_mul_adjugate_row _ a]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [adjugate_apply, updateRow_idem, updateRow_self]

private theorem aux_lem_17875 {B : Type} [CommRing B] [Algebra R B] [Algebra B K] (π : AuxNs4935 F B)
    (a : Fin g) : IsUnit (π.aux_sym_257 a) := by
  unfold AuxNs4935.aux_sym_257 auxDef_9852
  split_ifs
  exacts [isUnit_one, π.fld_1266]

def matrixAlgHomDef_5 {B : Type} [CommRing B] [Algebra R B] [Algebra B K] (π : AuxNs4935 F B) :
    Matrix (Fin g) (Fin g) K :=
  fun a j => π.fld_1200.aux_sym_9082 π.base a j / algebraMap B K (π.aux_sym_257 a)

private theorem alg_hom_sum_eq_lem_4 {B E : Type} [CommRing B] [Algebra R B] [Algebra B K]
    [IsScalarTower R B K] (π : AuxNs4935 F B) (ι : E → F.fld_1262) (e : E) (a : Fin g) :
    algebraMap B K (algHomDef_139 π ι e a) = ∑ j, matrixAlgHomDef_5 π a j * F.fld_1612 (ι e) j := by
  obtain ⟨u, hu⟩ := aux_lem_17875 π a
  have hw : algebraMap B K (Ring.inverse (π.aux_sym_257 a)) = (algebraMap B K (π.aux_sym_257 a))⁻¹ := by
    rw [← hu, Ring.inverse_unit]
    exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])
  have hm : algebraMap R K (F.minor (Function.update π.base a (ι e))) = π.fld_1200.volume *
      ((Matrix.of fun i j => F.fld_1612 (π.base i) j).updateRow a (F.fld_1612 (ι e))).det := by
    rw [IsScalarTower.algebraMap_apply R B K, ← π.aux_sym_4906, π.fld_1200.alg_hom_fld_9, π.fld_2633]
    congr 2
    ext i j
    by_cases hi : i = a
    · subst hi
      simp
    · simp [hi]
  rw [algHomDef_139, map_mul, hw, ← IsScalarTower.algebraMap_apply, hm, det_sum_eq_of_matrix_lem_16,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [matrixAlgHomDef_5, AuxNs1344.aux_sym_9082, π.fld_2633]
  ring

private theorem sum_eq_of_derivation_lem_32 {B S ι : Type} [CommRing B] [CommRing S] [Algebra B S]
    (s : Finset ι) (f : ι → Derivation B S S) (z : S) : (∑ j ∈ s, f j) z = ∑ j ∈ s, f j z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

private theorem deriv_sum_eq_lem_5 {k : Type} [Field k] {ρ : F.AuxNs353 k} {h : R} {T : Type} [CommRing T]
    [Algebra ρ.Red T] (P : AuxNs6725 ρ h T) (a : Fin g) (z : aux_sym_2624 (aux_decl_45 K h) F.coord) :
    (letI := P.algebra; (P.aux_sym_3970.derivation_fld a z : K)) = ∑ j, matrixAlgHomDef_5 P.patch a j * F.deriv j z := by
  letI := P.algebra
  have h1 := P.standard.2.2.2.2.2.2 a z
  have hw : algebraMap (aux_decl_45 K h) K (P.patch.aux_sym_257 a) ≠ 0 := ((aux_lem_17875 P.patch a).map _).ne_zero
  simp only [AuxNs1344.field, sum_eq_of_derivation_lem_32, Derivation.smul_apply,
    P.patch.deriv_eq, smul_eq_mul] at h1
  simp only [matrixAlgHomDef_5, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [eq_div_iff hw, mul_comm, h1]

private theorem mem_of_derivation_lem_15 {B S : Type} [CommRing B] [CommRing S] [Algebra B S]
    (D : Derivation ℤ S S) (s : Set S) (hb : ∀ b, D (algebraMap B S b) ∈ Algebra.adjoin B s)
    (hs : ∀ x ∈ s, D x ∈ Algebra.adjoin B s) : ∀ z ∈ Algebra.adjoin B s, D z ∈ Algebra.adjoin B s := by
  intro z hz
  induction hz using Algebra.adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap b => exact hb b
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

private def derivationDef_46 {B : Type} [CommRing B] [Algebra B K] (A : Subalgebra B K)
    (D : Derivation ℤ K K) (hA : ∀ z ∈ A, D z ∈ A) : Derivation ℤ A A where
  toFun z := ⟨D (z : K), hA _ z.2⟩
  map_add' x y := Subtype.ext (by simp)
  map_smul' n x := Subtype.ext (by simp)
  map_one_eq_zero' := Subtype.ext (by simp)
  leibniz' x y := Subtype.ext (by simp [D.leibniz])

private theorem eq_of_matrix_det_lem_23 {L : Type} [Field L] (A M N v : Matrix (Fin g) (Fin g) L)
    (hN : N = M * Aᵀ) (aux_sym_6395 : IsUnit N.det) : Aᵀ * (N⁻¹ * (M * v * Mᵀ) * (N⁻¹)ᵀ) * A = v := by
  have h1 : Aᵀ * (N⁻¹ * M) = 1 := by
    rw [mul_eq_one_comm, Matrix.mul_assoc, ← hN, nonsing_inv_mul _ aux_sym_6395]
  calc Aᵀ * (N⁻¹ * (M * v * Mᵀ) * (N⁻¹)ᵀ) * A = (Aᵀ * (N⁻¹ * M)) * v * (Aᵀ * (N⁻¹ * M))ᵀ := by
        simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    _ = v := by rw [h1]; simp

private theorem eq_of_matrix_lem_657 {L : Type} [CommRing L] (A v : Matrix (Fin g) (Fin g) L)
    (x y : Fin g → L) : (A *ᵥ y) ⬝ᵥ (v *ᵥ (A *ᵥ x)) = y ⬝ᵥ ((Aᵀ * v * A) *ᵥ x) := by
  rw [dotProduct_comm, dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, mulVec_mulVec,
    mulVec_mulVec, Matrix.mul_assoc]

private theorem sum_of_matrix_lem_3 {L : Type} [CommRing L] (A v : Matrix (Fin g) (Fin g) L)
    (x y : Fin g → L) : ∑ a, ∑ b, v a b * ((∑ l, A b l * x l) * (∑ j, A a j * y j)) =
      ∑ j, ∑ l, (Aᵀ * v * A) j l * (x l * y j) := by
  have h1 : ∑ a, ∑ b, v a b * ((∑ l, A b l * x l) * (∑ j, A a j * y j)) =
      (A *ᵥ y) ⬝ᵥ (v *ᵥ (A *ᵥ x)) := by
    simp only [dotProduct, mulVec]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  have h2 : ∑ j, ∑ l, (Aᵀ * v * A) j l * (x l * y j) = y ⬝ᵥ ((Aᵀ * v * A) *ᵥ x) := by
    simp only [dotProduct, mulVec]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [h1, h2, eq_of_matrix_lem_657]

private theorem eq_of_derivation_lem_540 {B S : Type} [CommRing B] [CommRing S] [Algebra B S]
    (D : Derivation B S S) (u u' : Sˣ) :
    D u * ↑u⁻¹ - D u' * ↑u'⁻¹ = D (↑u * ↑u'⁻¹) * (↑u' * ↑u⁻¹) := by
  have h1 : D (↑u'⁻¹ : S) = -(↑u'⁻¹ : S) ^ 2 * D u' := by
    have := D.leibniz_of_mul_eq_one (a := (↑u'⁻¹ : S)) (b := ↑u') (by simp)
    simpa [smul_eq_mul] using this
  rw [D.leibniz, h1, smul_eq_mul, smul_eq_mul]
  have hu : (u : S) * ↑u⁻¹ = 1 := u.mul_inv
  have hu' : (u' : S) * ↑u'⁻¹ = 1 := u'.mul_inv
  linear_combination (D u' * ↑u'⁻¹ * (↑u * ↑u⁻¹) - D u * ↑u⁻¹) * hu' + (D u' * ↑u'⁻¹) * hu

private theorem deriv_sum_eq_lem_3 {k : Type} [Field k] {ρ : F.AuxNs353 k} {h : R} {T : Type} [CommRing T]
    [Algebra ρ.Red T] (P : AuxNs6725 ρ h T) (b : Fin g) (c : F.fld_219) :
    (auxDef_75 P b c : K) = ∑ l, matrixAlgHomDef_5 P.patch b l *
      (F.deriv l (F.coord c / F.coord F.origin) / (F.coord c / F.coord F.origin)) := by
  letI := P.algebra
  show (P.aux_sym_3970.derivation_fld b (auxDef_6989 (aux_decl_45 K h) F.aux_sym_9665 F.origin c) : K) *
    (F.coord F.origin / F.coord c) = _
  rw [deriv_sum_eq_lem_5, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  show matrixAlgHomDef_5 P.patch b l * F.deriv l (F.coord c / F.coord F.origin) * (F.coord F.origin / F.coord c) = _
  rw [div_eq_mul_inv _ (F.coord c / F.coord F.origin), inv_div]
  ring

theorem aux_lem_8602 (h₁ : matrixDetAlgHomDef_4) (h₂ : derivationAlgHomDef_8) : auxDef_7631 := by
  intro R K E Θ _ _ _ _ g F ι Λ k _ ρ h T _ _ _ _ P hg hh ⟨o, ho⟩ h_step_45031
  letI := P.algebra
  refine ⟨{ η := algHomDef_139 P.patch ι, det_eq := ?_, ℓ := auxDef_75 P, sub_mem := ?_, fld_388 := ?_ }, rfl⟩
  · intro I
    rw [h_step_45031.2.1 I]
    exact h₁ R K g F (aux_decl_45 K h) P.patch hg (ι ∘ I)
  · intro b c c'
    have hlc := P.standard.2.2.1
    have key := eq_of_derivation_lem_540 (P.aux_sym_3970.derivation_fld b) (auxDef_6989 (aux_decl_45 K h) F.aux_sym_9665 F.origin c)
      (auxDef_6989 (aux_decl_45 K h) F.aux_sym_9665 F.origin c')
    change P.aux_sym_3970.red (auxDef_75 P b c) - P.aux_sym_3970.red (auxDef_75 P b c') ∈ P.aux_sym_3970.overlap c c'
    rw [← map_sub, show auxDef_75 P b c - auxDef_75 P b c' = _ from key, map_mul]
    refine Subalgebra.mul_mem _ ?_ ?_
    · have hx : ((auxDef_6989 (aux_decl_45 K h) F.aux_sym_9665 F.origin c : aux_sym_2624 (aux_decl_45 K h) F.coord) *
          ↑(auxDef_6989 (aux_decl_45 K h) F.aux_sym_9665 F.origin c')⁻¹) ∈ P.aux_sym_3970.aux_sym_4269 c' := by
        rw [hlc]
        exact Algebra.subset_adjoin ⟨c, by simp⟩
      convert P.aux_sym_3970.fld_2070 c c' (P.aux_sym_3970.fld_2992 b c' _ (P.aux_sym_3970.aux_sym_9511 c' _ hx)) using 1
      exact (P.aux_sym_3970.fld_181 b _).symm
    · have hy : ((auxDef_6989 (aux_decl_45 K h) F.aux_sym_9665 F.origin c' : aux_sym_2624 (aux_decl_45 K h) F.coord) *
          ↑(auxDef_6989 (aux_decl_45 K h) F.aux_sym_9665 F.origin c)⁻¹) ∈ P.aux_sym_3970.aux_sym_4269 c := by
        rw [hlc]
        exact Algebra.subset_adjoin ⟨c', by simp⟩
      exact P.aux_sym_3970.fld_421 c c' (P.aux_sym_3970.aux_sym_9511 c _ hy)
  · intro f i
    obtain ⟨v, d, hd₁, hd₂, hd₃, h_step_16775, h_step_40542⟩ := h_step_45031.2.2 f i
    have hle : aux_decl_45 K (F.den o) ≤ aux_decl_45 K h := (aux_lem_14223 R K F.injective h hh).2 _ ho
    have h_step_4656 : algebraMap R K (F.jacobian f) ≠ 0 := fun e =>
      ρ.fld_1211 f (by rw [F.injective (e.trans (map_zero _).symm), map_zero])
    have hbase : ∀ c (b : aux_decl_45 K h), d c (algebraMap (aux_decl_45 K h) K b) =
        algebraMap (aux_decl_45 K h) K ((P.patch.aux_sym_9004 f).part i b) :=
      fun c => h₂ R K g F (aux_decl_45 K h) P.patch f i (d c) h_step_4656 (hd₁ c)
    have hsub : ∀ c, ∀ w ∈ aux_sym_7565 (aux_decl_45 K (F.den o)) F.coord c, w ∈ aux_sym_7565 (aux_decl_45 K h) F.coord c := by
      intro c w hw
      induction hw using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨a', rfl⟩ := hx
        exact aux_mem_lem_2352 F.coord a' c
      | algebraMap b => exact Subalgebra.algebraMap_mem (aux_sym_7565 (aux_decl_45 K h) F.coord c) (⟨b, hle b.2⟩ : aux_decl_45 K h)
      | add x y _ _ hx hy => exact add_mem hx hy
      | mul x y _ _ hx hy => exact mul_mem hx hy
    have h_step_206 : ∀ c a, d c (F.coord a / F.coord c) ∈ aux_sym_7565 (aux_decl_45 K h) F.coord c :=
      fun c a => hsub c _ (hd₂ o c a)
    have h_step_44887 : ∀ c, ∀ z ∈ aux_sym_2624 (aux_decl_45 K h) F.coord, d c z ∈ aux_sym_2624 (aux_decl_45 K h) F.coord := by
      intro c
      refine mem_of_derivation_lem_15 (B := aux_decl_45 K h) (d c) _ (fun b => ?_) ?_
      · rw [hbase]
        exact Subalgebra.algebraMap_mem _ _
      · rintro _ ⟨⟨a, b⟩, rfl⟩
        have e : F.coord a / F.coord b = F.coord a / F.coord c * (F.coord b / F.coord c)⁻¹ := by
          rw [inv_div, div_mul_div_cancel₀ (F.aux_sym_9665 c)]
        have hT : ∀ x y, F.coord x / F.coord y ∈ aux_sym_2624 (aux_decl_45 K h) F.coord := aux_mem_lem_344 _ _
        have hD : ∀ x, d c (F.coord x / F.coord c) ∈ aux_sym_2624 (aux_decl_45 K h) F.coord :=
          fun x => aux_le_lem_5972 _ _ c (h_step_206 c x)
        have hI : (F.coord b / F.coord c)⁻¹ ∈ aux_sym_2624 (aux_decl_45 K h) F.coord := by
          rw [inv_div]
          exact hT c b
        show d c (F.coord a / F.coord b) ∈ aux_sym_2624 (aux_decl_45 K h) F.coord
        rw [e, Derivation.leibniz, Derivation.leibniz_inv, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        exact add_mem (mul_mem (hT a c) (mul_mem (neg_mem (pow_mem hI 2)) (hD b))) (mul_mem hI (hD a))
    have hcoe : ∀ a c, (((auxDef_6989 (aux_decl_45 K h) F.aux_sym_9665 F.origin a *
        (auxDef_6989 (aux_decl_45 K h) F.aux_sym_9665 F.origin c)⁻¹ : (aux_sym_2624 (aux_decl_45 K h) F.coord)ˣ) :
          aux_sym_2624 (aux_decl_45 K h) F.coord) : K) = F.coord a / F.coord c := fun a c => by
      show F.coord a / F.coord F.origin * (F.coord F.origin / F.coord c) = _
      exact div_mul_div_cancel₀ (F.aux_sym_9665 _)
    have h_step_28292 : ∀ c, ∀ x ∈ aux_sym_7565 (aux_decl_45 K h) F.coord c, ∃ w ∈ subalgebraDef_21 (aux_decl_45 K h)
        (auxDef_6989 (aux_decl_45 K h) F.aux_sym_9665 F.origin) c, (w : K) = x := by
      intro c x hx
      have aux_sym_5060 : aux_sym_7565 (aux_decl_45 K h) F.coord c ≤ (subalgebraDef_21 (aux_decl_45 K h)
          (auxDef_6989 (aux_decl_45 K h) F.aux_sym_9665 F.origin) c).map (aux_sym_2624 (aux_decl_45 K h) F.coord).val := by
        refine Algebra.adjoin_le ?_
        rintro _ ⟨a, rfl⟩
        exact ⟨_, Algebra.subset_adjoin ⟨a, rfl⟩, hcoe a c⟩
      obtain ⟨w, hw, rfl⟩ := Subalgebra.mem_map.1 (aux_sym_5060 hx)
      exact ⟨w, hw, rfl⟩
    let d' : F.fld_219 → Derivation ℤ (aux_sym_2624 (aux_decl_45 K h) F.coord) (aux_sym_2624 (aux_decl_45 K h) F.coord) :=
      fun c => derivationDef_46 (aux_sym_2624 (aux_decl_45 K h) F.coord) (d c) (h_step_44887 c)
    let aux_sym_8984 : Matrix (Fin g) (Fin g) K := Matrix.of fun i j => F.fld_1612 (P.patch.base i) j
    let aux_sym_4453 : Matrix (Fin g) (Fin g) (aux_decl_45 K h) :=
      Matrix.of fun i a => algHomDef_139 P.patch id (P.patch.base i) a
    have h_step_49092 : IsUnit aux_sym_4453.det := by
      rw [h₁ R K g F (aux_decl_45 K h) P.patch hg P.patch.base, ← P.patch.aux_sym_4906]
      exact P.patch.fld_1266
    have aux_sym_1206 : aux_sym_4453.map (algebraMap (aux_decl_45 K h) K) = aux_sym_8984 * (matrixAlgHomDef_5 P.patch)ᵀ := by
      ext i a
      simp only [Matrix.map_apply, Matrix.of_apply, aux_sym_4453, aux_sym_8984, Matrix.mul_apply, transpose_apply]
      rw [alg_hom_sum_eq_lem_4]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hinv : (aux_sym_4453⁻¹).map (algebraMap (aux_decl_45 K h) K) = (aux_sym_4453.map (algebraMap (aux_decl_45 K h) K))⁻¹ := by
      refine (inv_eq_right_inv ?_).symm
      rw [← Matrix.map_mul, mul_nonsing_inv _ h_step_49092, Matrix.map_one _ (map_zero _) (map_one _)]
    let aux_sym_9382 : Matrix (Fin g) (Fin g) (aux_decl_45 K h) := fun i i' =>
      ⟨F.fld_1612 (P.patch.base i) ⬝ᵥ v *ᵥ F.fld_1612 (P.patch.base i'), hle (h_step_16775 o _ _)⟩
    have hX : aux_sym_9382.map (algebraMap (aux_decl_45 K h) K) = aux_sym_8984 * v * aux_sym_8984ᵀ := by
      ext i i'
      show F.fld_1612 (P.patch.base i) ⬝ᵥ v *ᵥ F.fld_1612 (P.patch.base i') = _
      simp only [aux_sym_8984, Matrix.mul_apply, transpose_apply, Matrix.of_apply, dotProduct, mulVec,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    let v' : Matrix (Fin g) (Fin g) (aux_decl_45 K h) := aux_sym_4453⁻¹ * aux_sym_9382 * (aux_sym_4453⁻¹)ᵀ
    have hv' : (matrixAlgHomDef_5 P.patch)ᵀ * v'.map (algebraMap (aux_decl_45 K h) K) * matrixAlgHomDef_5 P.patch = v := by
      have h_step_22608 : IsUnit (aux_sym_4453.map (algebraMap (aux_decl_45 K h) K)).det := by
        have := h_step_49092.map (algebraMap (aux_decl_45 K h) K)
        rw [RingHom.map_det] at this
        exact this
      rw [show v'.map (algebraMap (aux_decl_45 K h) K) = (aux_sym_4453.map (algebraMap (aux_decl_45 K h) K))⁻¹ *
          (aux_sym_8984 * v * aux_sym_8984ᵀ) * ((aux_sym_4453.map (algebraMap (aux_decl_45 K h) K))⁻¹)ᵀ by
        simp only [v', Matrix.map_mul, transpose_map, hinv, hX]]
      rw [aux_sym_1206] at h_step_22608 ⊢
      exact eq_of_matrix_det_lem_23 _ aux_sym_8984 _ v rfl h_step_22608
    have hℓ := deriv_sum_eq_lem_3 P
    refine ⟨v', d', fun c b => Subtype.ext (hbase c b), fun c z hz => ?_, fun c z => ?_, fun a e e' => ?_⟩
    · change z ∈ P.aux_sym_3970.aux_sym_4269 c at hz
      change d' c z ∈ P.aux_sym_3970.aux_sym_4269 c
      rw [P.standard.2.2.1] at hz ⊢
      refine mem_of_derivation_lem_15 (d' c) _ (fun b => ?_) ?_ z hz
      · rw [show d' c (algebraMap _ _ b) = algebraMap _ _ ((P.patch.aux_sym_9004 f).part i b) from
          Subtype.ext (hbase c b)]
        exact Subalgebra.algebraMap_mem _ _
      · rintro _ ⟨a, rfl⟩
        obtain ⟨w, hw, hwz⟩ := h_step_28292 c _ (h_step_206 c a)
        have h_step_54001 : d' c ((auxDef_6989 (aux_decl_45 K h) F.aux_sym_9665 F.origin a *
            (auxDef_6989 (aux_decl_45 K h) F.aux_sym_9665 F.origin c)⁻¹ : (aux_sym_2624 (aux_decl_45 K h) F.coord)ˣ) :
              aux_sym_2624 (aux_decl_45 K h) F.coord) = w := by
          refine Subtype.ext ?_
          show d c _ = _
          rw [hwz]
          exact congrArg (d c) (hcoe a c)
        rw [h_step_54001]
        exact hw
    · apply Subtype.ext
      have h_step_21428 : P.aux_sym_3970.origin = F.origin := P.standard.2.2.2.2.2.1
      show d c (z : K) = ((d' P.aux_sym_3970.origin z - ∑ a, ∑ b,
        v' a b • (auxDef_75 P b c * P.aux_sym_3970.derivation_fld a z) : aux_sym_2624 (aux_decl_45 K h) F.coord) : K)
      rw [h_step_21428, hd₃ c z]
      push_cast
      congr 1
      rw [← hv', ← sum_of_matrix_lem_3]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      show _ = algebraMap (aux_decl_45 K h) K (v' a b) * ((auxDef_75 P b c : K) * (P.aux_sym_3970.derivation_fld a z : K))
      rw [hℓ b c, deriv_sum_eq_lem_5]
      rfl
    · have hη : ∀ e, (algebraMap (aux_decl_45 K h) K) ∘ algHomDef_139 P.patch ι e =
          matrixAlgHomDef_5 P.patch *ᵥ F.fld_1612 (ι e) :=
        fun e => funext fun a => alg_hom_sum_eq_lem_4 P.patch ι e a
      have h_step_27897 : ∀ w : Fin g → aux_decl_45 K h, (algebraMap (aux_decl_45 K h) K) ∘ (v' *ᵥ w) =
          v'.map (algebraMap (aux_decl_45 K h) K) *ᵥ ((algebraMap (aux_decl_45 K h) K) ∘ w) :=
        fun w => funext fun a => RingHom.map_mulVec _ _ _ _
      apply P.patch.injective
      show algebraMap (aux_decl_45 K h) K (2 ^ g * algebraMap R (aux_decl_45 K h) (Λ.t a) ^ 2 *
          (algHomDef_139 P.patch ι e ⬝ᵥ v' *ᵥ algHomDef_139 P.patch ι e')) =
        algebraMap (aux_decl_45 K h) K (∑ c, algebraMap R (aux_decl_45 K h) (Λ.R a e e' c) *
          (P.patch.aux_sym_9004 f).part i (algebraMap R (aux_decl_45 K h) (Λ.t c)))
      rw [map_mul, map_mul, map_pow, map_pow, map_ofNat, RingHom.map_dotProduct, h_step_27897, hη, hη,
        eq_of_matrix_lem_657, hv', ← IsScalarTower.algebraMap_apply, h_step_40542 a e e', map_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_mul, ← IsScalarTower.algebraMap_apply, ← hbase F.origin, ← IsScalarTower.algebraMap_apply]

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs2540
