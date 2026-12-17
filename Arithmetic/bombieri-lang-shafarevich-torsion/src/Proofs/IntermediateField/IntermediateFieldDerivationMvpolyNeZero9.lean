import Proofs.General.AuxDefs4
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEqZero3
import Proofs.Derivation.DerivationRingHomAlgHom2
set_option autoImplicit false

noncomputable section

open MvPolynomial aux_sym_4033 aux_sym_4033.AuxNs6644 Matrix

namespace aux_sym_7646

namespace AuxNs3988

theorem push {E L : Type} [Field E] [Field L] (f : E →+* L) {p m : ℕ} (O : ValuationSubring L) {τ₀ : Fin p → E} {τ : Fin p → L}
    (hτ : ∀ a, f (τ₀ a) = τ a) {π : (Fin m → Fin p) → E} {M' M : Matrix (Fin p) (Fin p) E} (h : M' * M = 1)
    (q : ∀ i (I : Fin m → Fin p), aux_sym_62 τ₀ i * aux_decl_828 π (fun t => M' (I t)) ∈ O.comap f) :
    M'.map f * (Mᵀ.map f)ᵀ = 1 ∧ ∀ i (I : Fin m → Fin p), aux_sym_62 τ i * aux_decl_828 (f ∘ π) (fun t => M'.map f (I t)) ∈ O := by
  refine ⟨(Matrix.map_mul (L := M') (M := M) (f := f)).symm.trans (by rw [h, Matrix.map_one _ f.map_zero f.map_one]), fun i I => ?_⟩
  have := ValuationSubring.mem_comap.1 (q i I)
  rw [map_mul, aux_eq_lem_5156, funext hτ, aux_decl_828, map_sum] at this
  simp only [map_mul, map_prod] at this
  exact this

theorem aux_decl_21 (o : AuxStruct3) (co : matrixCoeffDef_4) {r n n' d a₀ b₀ p : ℕ} (E L J : Type) [Field E] [Field L] [Algebra aux_sym_4014 E] [Algebra aux_sym_4014 L]
    [Algebra E L] [IsScalarTower aux_sym_4014 E L] [Finite J] (τ : Fin p → L) (F : aux_sym_6570 r n L) (h : J → GL (Fin n) L) (τ₀ : Fin p → E)
    (F₀ : aux_sym_6570 r n E) (h₀ : J → GL (Fin n) E) (hτ : ∀ a, algebraMap E L (τ₀ a) = τ a)
    (hF : map (algebraMap E L) F₀ = F) (hh : ∀ j, (h₀ j).val.map (algebraMap E L) = (h j).val)
    (fg : (⊤ : IntermediateField aux_sym_4014 E).FG) (ha : 0 < a₀) (hb : 0 < b₀) (hp : 0 < p) (aux_sym_5436 : AlgebraicIndependent aux_sym_4014 τ)
    (aux_sym_10448 : AuxNs2921 n' d a₀ b₀ F) (aux_sym_6944 : ∀ (D : Derivation aux_sym_4014 L L) Y, derivationCoeffSumDef D F = mvpolyMatrixSumDef_6 Y F → ∀ a, D (τ a) = 0)
    (gen : ∀ D : Derivation aux_sym_4014 L L, (∀ a, D (τ a) = 0) → ∀ y : E, D (algebraMap E L y) = 0) :
    ∃ (m : ℕ) (π : (Fin m → Fin p) → L), π ≠ 0 ∧ ∀ O : ValuationSubring L, Over aux_sym_4014 O →
      (∃ (z : Fin p → L) (M M' : Matrix (Fin p) (Fin p) L), M' * Mᵀ = 1 ∧
        (∀ (D : Derivation aux_sym_4014 L L) b, ∑ a, M b a * D (τ a) = D (z b) / z b) ∧
          ∀ i (I : Fin m → Fin p), aux_sym_62 τ i * aux_decl_828 π (fun t => M' (I t)) ∈ O) ∧
      ∀ j, AuxNs6688 (n - (n' + 1)) d O (aux_sym_6299 (h j).val F) → ∃ (α : Fin p → aux_sym_384 r n →₀ ℕ) (M M' : Matrix (Fin p) (Fin p) L),
        M' * Mᵀ = 1 ∧ (∀ (D : Derivation aux_sym_4014 L L) b, ∑ a, M b a * D (τ a) = D ((aux_sym_6299 (h j).val F).coeff (α b))) ∧
          ∀ i (I : Fin m → Fin p), aux_sym_62 τ i * aux_decl_828 π (fun t => M' (I t)) ∈ O := by
  have aux_sym_572 := o.aux_sym_7306
  have aux_sym_6682 := o.aux_sym_6299
  have inj : Function.Injective (algebraMap E L) := (algebraMap E L).injective
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap aux_sym_4014 E).injective
  obtain ⟨e⟩ := o.fld_1699 r n (n - (n' + 1)) d
  obtain ⟨ext, rep⟩ := (aux_sym_572 aux_sym_4014 L).2.2 E
  have kill : ∀ D : Derivation aux_sym_4014 E E, (∀ a, D (τ₀ a) = 0) → D = 0 := fun D hD => by
    obtain ⟨D', hD'⟩ := ext D
    refine Derivation.ext fun y => inj ?_
    rw [← hD', gen D' (fun a => by rw [← hτ, hD', hD, map_zero]) y, Derivation.zero_apply, map_zero]
  have h_step_40874 : AlgebraicIndependent aux_sym_4014 τ₀ := AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom aux_sym_4014 E L) (by
    have : (IsScalarTower.toAlgHom aux_sym_4014 E L) ∘ τ₀ = τ := funext hτ
    rwa [this])
  have tb : IsTranscendenceBasis aux_sym_4014 τ₀ := aux_lem_9074 h_step_40874 fun y => ((aux_sym_572 aux_sym_4014 E).1 _ y).2 fun D hD => by
    rw [kill D fun a => hD _ ⟨a, rfl⟩, Derivation.zero_apply]
  obtain ⟨δ, hδ⟩ := (aux_sym_572 aux_sym_4014 E).2.1 p τ₀ h_step_40874
  have h_step_49966 : AuxNs2921 n' d a₀ b₀ F₀ := ((o.fld_484 r n n' d a₀ b₀ E F₀).2 L (algebraMap E L)).1 (by rwa [hF])
  have mp := fun P : aux_sym_6570 r n E => (aux_sym_6682 r n E P).2.2.2.2.2.1 L (algebraMap E L)
  have down : ∀ (O : ValuationSubring L) (P : aux_sym_6570 r n E), auxDef_4469 d P →
      (∀ α, (map (algebraMap E L) P).coeff α ∈ O) →
      (∃ l, O.valuation (mvpolyRingHomCoeffDef (map (algebraMap E L) P) (e.φ l)) = 1) → AuxNs6688 (n - (n' + 1)) d (O.comap (algebraMap E L)) P := by
    intro O P hP h1 ⟨l, hl⟩
    refine (e.good E _ P hP).2 ⟨fun α => ?_, l, ?_⟩
    · rw [ValuationSubring.mem_comap, ← coeff_map]
      exact h1 α
    · rw [(mp P).2.2.2.1] at hl
      exact comap_eq_of_ring_hom_lem_4 O _ _ hl
  have h_step_41309 : ∀ (D : Derivation aux_sym_4014 E E) Y, derivationCoeffSumDef D F₀ = mvpolyMatrixSumDef_6 Y F₀ → D = 0 := fun D Y hY => by
    obtain ⟨D', hD'⟩ := ext D
    have e1 : derivationCoeffSumDef D' F = map (algebraMap E L) (derivationCoeffSumDef D F₀) := by
      refine MvPolynomial.ext _ _ fun α => ?_
      rw [((aux_sym_6682 r n L F).2.2.2.2.2.2.2.2.2 aux_sym_4014 D').1, coeff_map, ((aux_sym_6682 r n E F₀).2.2.2.2.2.2.2.2.2 aux_sym_4014 D).1, ← hF, coeff_map, hD']
    rw [hY, (mp F₀).2.1, hF] at e1
    refine kill D fun a => inj ?_
    rw [← hD', hτ, aux_sym_6944 D' _ e1 a, map_zero]
  obtain ⟨m, π, hs, H⟩ := co r n n' d a₀ b₀ p E τ₀ δ F₀ ha hb ⟨fg, tb, hδ⟩ h_step_49966 h_step_41309 J h₀ hp
  refine ⟨m, algebraMap E L ∘ π, fun z => hs (funext fun I => (map_eq_zero _).1 (congrFun z I)), fun O hO => ?_⟩
  have h_step_26703 : Over aux_sym_4014 (O.comap (algebraMap E L)) := fun a => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact hO a
  obtain ⟨⟨z, M', aux_sym_7014, aux_sym_619⟩, H2⟩ := H _ h_step_26703
  refine ⟨⟨fun b => algebraMap E L (z b), _, _, (push _ O hτ aux_sym_7014 aux_sym_619).1, fun D b => ?_, (push _ O hτ aux_sym_7014 aux_sym_619).2⟩, fun j hj => ?_⟩
  · rw [rep p τ₀ δ tb hδ D (z b), Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.map_apply, Matrix.transpose_apply, Matrix.of_apply, map_div₀, hτ]
    ring
  · have e2 : map (algebraMap E L) (aux_sym_6299 (h₀ j).val F₀) = aux_sym_6299 (h j).val F := by rw [(mp F₀).1, hh, hF]
    have g1 := (e.good L O _ (((aux_sym_6682 r n L F).2.2.2.1 d aux_sym_10448.aux_sym_3079).1 (h j).val)).1 hj
    rw [← e2] at g1
    obtain ⟨α, M', aux_sym_7014, aux_sym_619⟩ := H2 j (down O _ (((aux_sym_6682 r n E F₀).2.2.2.1 d h_step_49966.aux_sym_3079).1 (h₀ j).val) g1.1 g1.2)
    refine ⟨α, _, _, (push _ O hτ aux_sym_7014 aux_sym_619).1, fun D b => ?_, (push _ O hτ aux_sym_7014 aux_sym_619).2⟩
    rw [← e2, coeff_map, rep p τ₀ δ tb hδ D]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.map_apply, Matrix.transpose_apply, Matrix.of_apply, hτ]

end AuxNs3988

theorem aux_lem_14854 : AuxStruct3 → matrixCoeffDef_4 → derivationMatrixCoeffDef_2 := by
  intro o co r n n' d a₀ b₀ p L J _ _ _ _ τ F h ha hb hp aux_sym_5436 aux_sym_10448 aux_sym_6944 gen
  obtain ⟨_⟩ := AuxNs3988.aux_sym_240 L
  obtain ⟨E, τ₀, F₀, h₀, hτ, hF, hh, fg, kill⟩ := AuxNs5713.aux_lem_23551 (k := aux_sym_4014) τ F h
  obtain ⟨m, π, h_step_47251, H⟩ := AuxNs3988.aux_decl_21 o co E L J τ F h τ₀ F₀ h₀ hτ hF hh fg ha hb hp (AuxNs3988.aux_sym_294 aux_sym_4014 aux_sym_5436) aux_sym_10448
    (fun D Y e a => by
      obtain ⟨D', q⟩ := AuxNs3988.aux_decl_44 aux_sym_4014 D
      exact (q _).symm.trans (aux_sym_6944 D' Y (Eq.trans (by simp only [derivationCoeffSumDef, q]) e) a)) fun D hD y => by
      obtain ⟨D', q⟩ := AuxNs3988.aux_decl_44 aux_sym_4014 D
      obtain ⟨g1, g2⟩ := gen D' fun a => (q _).trans (hD a)
      refine kill D hD (fun α => ?_) (fun j i i' => (q _).symm.trans (g2 j i i')) y
      rw [← q, ← ((o.aux_sym_6299 r n L F).2.2.2.2.2.2.2.2.2 ℚ D').1, g1]
      simp
  refine ⟨m, π, h_step_47251, fun O hO => ?_⟩
  obtain ⟨⟨z, M, M', aux_sym_7014, aux_sym_619, aux_sym_2634⟩, H2⟩ := H O (AuxNs3988.aux_sym_7916 aux_sym_4014 hO)
  refine ⟨⟨z, M, M', aux_sym_7014, fun D b => ?_, aux_sym_2634⟩, fun j hj => ?_⟩
  · obtain ⟨D', q⟩ := AuxNs3988.up aux_sym_4014 o.aux_sym_7306 D
    simpa only [q] using aux_sym_619 D' b
  · obtain ⟨α, M, M', aux_sym_7014, aux_sym_619, aux_sym_2634⟩ := H2 j hj
    refine ⟨α, M, M', aux_sym_7014, fun D b => ?_, aux_sym_2634⟩
    obtain ⟨D', q⟩ := AuxNs3988.up aux_sym_4014 o.aux_sym_7306 D
    simpa only [q] using aux_sym_619 D' b

end aux_sym_7646
