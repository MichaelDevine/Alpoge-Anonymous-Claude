module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationIff2
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly100

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs828
open MvPolynomial

variable (S : AuxNs1802) {K K₀ : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]

def AuxNs2172 (Y : S.G.AuxStruct13 K) (D : Derivation S.E K₀ K₀) (δ : S.G.AuxStruct13 K₀) : Prop :=
  ∀ lam : Fin S.ω.g → S.E,
    (∀ v : Fin S.ω.g → S.E, (∃ D', S.derivationDef_128 D' Y = fun a => algebraMap S.E K (v a)) → ∑ a, lam a * v a = 0) →
    ∑ a, lam a • S.derivationDef_128 D δ a = 0


theorem aux_iff_lem_1221 {Y : S.G.AuxStruct13 K} {δ : S.G.AuxStruct13 K₀} : S.AuxNs5559 Y δ ↔ ∀ D, AuxNs2172 S Y D δ :=
  ⟨fun h D lam aux_sym_6910 => h lam aux_sym_6910 D, fun h lam aux_sym_6910 D => h D lam aux_sym_6910⟩

theorem eq_of_derivation_lem_697 (D : Derivation S.E K₀ K₀) (A B : S.G.AuxStruct13 K₀) :
    S.derivationDef_128 D (A + B) = S.derivationDef_128 D A + S.derivationDef_128 D B := by
  funext a
  simp only [AuxNs1802.derivationDef_128, map_add, Pi.add_apply]

theorem eq_of_derivation_lem_32 (D : Derivation S.E K₀ K₀) (A : S.G.AuxStruct13 K₀) : S.derivationDef_128 D (-A) = -S.derivationDef_128 D A := by
  funext a
  simp only [AuxNs1802.derivationDef_128, map_neg, Pi.neg_apply]

namespace AuxNs2172
variable {S} {Y : S.G.AuxStruct13 K} {D : Derivation S.E K₀ K₀}

theorem add {A B : S.G.AuxStruct13 K₀} (hA : AuxNs2172 S Y D A) (hB : AuxNs2172 S Y D B) : AuxNs2172 S Y D (A + B) := by
  intro lam aux_sym_6910
  rw [eq_of_derivation_lem_697]
  simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, hA lam aux_sym_6910, hB lam aux_sym_6910, add_zero]

theorem aux_sym_191 {A : S.G.AuxStruct13 K₀} (hA : AuxNs2172 S Y D A) : AuxNs2172 S Y D (-A) := by
  intro lam aux_sym_6910
  rw [eq_of_derivation_lem_32]
  simp only [Pi.neg_apply, smul_neg, Finset.sum_neg_distrib, hA lam aux_sym_6910, neg_zero]

theorem aux_sym_60 {A B : S.G.AuxStruct13 K₀} (hA : AuxNs2172 S Y D A) (hB : AuxNs2172 S Y D B) : AuxNs2172 S Y D (A - B) := by
  rw [sub_eq_add_neg]
  exact hA.add hB.aux_sym_191

theorem const (c : S.G.AuxStruct13 S.E) : AuxNs2172 S Y D (S.const K₀ c) := by
  intro lam _
  simp [S.eq_zero_of_derivation_lem_93]

end AuxNs2172

theorem aux_lem_4360 {Y : S.G.AuxStruct13 K} {δ : S.G.AuxStruct13 K₀} (h : S.AuxNs5559 Y δ) (f : K₀ ≃ₐ[S.E] K₀) :
    S.AuxNs5559 Y (S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) δ) := by
  rw [aux_iff_lem_1221] at h ⊢
  intro D lam aux_sym_6910
  have aux_sym_6589 : ∀ a, S.derivationDef_128 D (S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) δ) a =
      f (S.derivationDef_128 (AuxNs3494.derivationRingHomDef_7 f D) δ a) := fun a => by
    simp only [AuxNs1802.derivationDef_128]
    refine S.G.aux_lem_3786 S.homogeneous _ a _ _ (fun t => ?_) δ
    simp [AuxNs3494.eq_of_derivation_lem_531]
  have h0 := h (AuxNs3494.derivationRingHomDef_7 f D) lam aux_sym_6910
  calc ∑ a, lam a • S.derivationDef_128 D (S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) δ) a
      = f (∑ a, lam a • S.derivationDef_128 (AuxNs3494.derivationRingHomDef_7 f D) δ a) := by
        simp only [aux_sym_6589, map_sum, map_smul]
    _ = 0 := by rw [h0, map_zero]

theorem aux_lem_347 (f : K₀ ≃ₐ[S.E] K₀) (c : S.G.AuxStruct13 S.E) :
    S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) (S.const K₀ c) = S.const K₀ c := by
  simp only [AuxNs1802.const]
  rw [AuxNs3590.AuxNs4382.aux_eq_lem_195]
  have h : ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k).comp (IsScalarTower.toAlgHom S.k S.E K₀) =
      IsScalarTower.toAlgHom S.k S.E K₀ := AlgHom.ext fun t => f.commutes t
  rw [h]

theorem alg_hom_lem_164 (f g : K₀ ≃ₐ[S.E] K₀) (P : S.G.AuxStruct13 K₀) :
    S.G.map S.homogeneous (((f.trans g : K₀ ≃ₐ[S.E] K₀) : K₀ →ₐ[S.E] K₀).restrictScalars S.k) P =
      S.G.map S.homogeneous ((g : K₀ →ₐ[S.E] K₀).restrictScalars S.k)
        (S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) P) := by
  rw [AuxNs3590.AuxNs4382.aux_eq_lem_195]
  rfl

theorem alg_hom_lem_5 (f : K₀ ≃ₐ[S.E] K₀) (P : S.G.AuxStruct13 K₀) :
    S.G.map S.homogeneous ((f.symm : K₀ →ₐ[S.E] K₀).restrictScalars S.k)
      (S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) P) = P := by
  rw [AuxNs3590.AuxNs4382.aux_eq_lem_195]
  exact AuxNs3590.AuxStruct13.AuxNs346.ext (S.G.aux_lem_17408 S.homogeneous _ (AuxNs3590.AuxStruct13.aux_lem_21389 P)) (by simpa using AuxNs3590.AuxStruct13.aux_lem_21389 P)

theorem aux_eq_lem_15723 (f : K₀ ≃ₐ[S.E] K₀) (P : S.G.AuxStruct13 K₀) :
    S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k)
      (S.G.map S.homogeneous ((f.symm : K₀ →ₐ[S.E] K₀).restrictScalars S.k) P) = P := by
  simpa using alg_hom_lem_5 S f.symm P

end AuxNs3019.AuxNs3294.AuxNs828
