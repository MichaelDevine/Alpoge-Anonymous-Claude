module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs6
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly67
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq38
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation47
public import Proofs.NumberField.NumberFieldMvpolyPolyEq23

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs1802
open NumberField MvPolynomial
variable (S : AuxNs1802) {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

instance : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
instance : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective

theorem aux_lem_8981 {A : Type} [CommRing A] [Algebra S.E A] (i : A →ₐ[S.E] K) (hi : Function.Injective i)
    (φ : A →ₐ[S.E] L) : ∃ J : AddSubgroup (S.G.AuxStruct13 K × S.G.AuxStruct13 L),
      (∀ P p, (P, p) ∈ J ↔ ∃ z : Fin (S.r + 1) → A, P.AuxNs346 (fun l => i (z l)) ∧ p.AuxNs346 fun l => φ (z l)) ∧
      ∀ c, (S.const K c, S.const L c) ∈ J := by
  exact IntermediateFieldNumberFieldNs17.aux_lem_8981 S i hi φ

theorem aux_lem_25160 {P : S.G.AuxStruct13 K} {p : S.G.AuxStruct13 L} (h : P.AuxNs3351 S.E p) (n : ℤ) :
    (n • P).AuxNs3351 S.E (n • p) := by
  exact IntermediateFieldNumberFieldNs17.aux_lem_25160 S h n

theorem aux_iff_lem_537 (P : S.G.AuxStruct13 K) (δ : S.G.AuxStruct13 L) :
    S.mvpolyAevalDef_87 (S.aux_sym_2671 P) δ ↔ P.AuxNs3351 S.E δ := by
  exact IntermediateFieldNumberFieldNs17.aux_iff_lem_537 S P δ

theorem aux_lem_2460 (P : S.G.AuxStruct13 K) : ∃ (K₀ : IntermediateField S.E K) (P₀ : S.G.AuxStruct13 K₀),
    S.AuxNs48 P₀ ∧ S.G.map S.homogeneous (K₀.val.restrictScalars S.k) P₀ = P := by
  exact IntermediateFieldNumberFieldNs17.aux_lem_2460 S P

theorem AuxNs48.aux_sym_5582 {P : S.G.AuxStruct13 K} (h : S.AuxNs48 P) {ξ b} (hξ : P.AuxNs346 ξ) (hb : ξ b = 1) :
    IntermediateField.adjoin S.E (Set.range ξ) = ⊤ := by
  exact IntermediateFieldNumberFieldNs17.AuxNs48.aux_sym_5582 S h hξ

theorem eq_of_alg_hom_lem_17 (f : K →ₐ[S.E] L) (P : S.G.AuxStruct13 K) :
    S.aux_sym_2671 (S.G.map S.homogeneous (f.restrictScalars S.k) P) = S.aux_sym_2671 P := by
  exact IntermediateFieldNumberFieldNs17.eq_of_alg_hom_lem_17 S f P

theorem AuxNs48.alg_hom_eq_lem_17 {P : S.G.AuxStruct13 K} (h : S.AuxNs48 P) {Q : S.G.AuxStruct13 L} (hPQ : P.AuxNs3351 S.E Q)
    (hQP : Q.AuxNs3351 S.E P) : ∃ f : K →ₐ[S.E] L, S.G.map S.homogeneous (f.restrictScalars S.k) P = Q := by
  exact IntermediateFieldNumberFieldNs17.AuxNs48.alg_hom_eq_lem_17 S h hPQ hQP

theorem aux_iff_lem_1318 (P : S.G.AuxStruct13 K) (b : S.G.AuxStruct13 S.E) :
    b ∈ S.aux_sym_9847 P ↔ ∀ p ∈ S.aux_sym_2671 P, p + b ∈ S.aux_sym_2671 P := by
  exact IntermediateFieldNumberFieldNs34.aux_iff_lem_1318 S P b

theorem AuxNs48.aux_lem_14754 {P : S.G.AuxStruct13 K} (h : S.AuxNs48 P) :
    ∃ τ : Multiplicative (S.aux_sym_9847 P) →* (K ≃ₐ[S.E] K), ∀ b : S.aux_sym_9847 P,
      S.G.map S.homogeneous ((τ (.ofAdd b) : K →ₐ[S.E] K).restrictScalars S.k) P = P + S.const K b := by
  exact IntermediateFieldNumberFieldNs34.AuxNs48.aux_lem_14754 S h

theorem _root_.AuxNs3019.AuxNs3294.AuxNs53.aux_lem_584 {A M X : Type} [AddCommGroup A] [Group M] [MulAction M X]
    {H : AddSubgroup A} (hH : AuxNs53 H) (τ : Multiplicative H →* M) {x : X}
    (hx : (Set.range fun b => τ b • x).Finite) (b : Multiplicative H) : τ b • x = x := by
  exact NumberFieldMvpolyNs16.aux_eq_lem_3136 hH τ hx b

theorem eq_zero_of_derivation_lem_93 (D : Derivation S.E K K) (c : S.G.AuxStruct13 S.E) : S.derivationDef_128 D (S.const K c) = 0 := by
  exact IntermediateFieldNumberFieldNs20.eq_zero_of_derivation_lem_93 S D c

theorem derivation_submodule_iff_of_alg_hom_lem (f : K →ₐ[S.E] L) {n : Type} [Finite n] (P : n → S.G.AuxStruct13 K) (v : n → Fin S.ω.g → L) :
    (∃ D : Derivation S.E L L, ∀ i, S.derivationDef_128 D (S.G.map S.homogeneous (f.restrictScalars S.k) (P i)) = v i) ↔
      v ∈ Submodule.span L (Set.range fun (D : Derivation S.E K K) i a => f (S.derivationDef_128 D (P i) a)) := by
  exact IntermediateFieldNumberFieldNs20.derivation_submodule_iff_of_alg_hom_lem S f P v

theorem derivation_alg_hom_iff_lem_2 (f : K →ₐ[S.E] L) (P : S.G.AuxStruct13 K) (v : Fin S.ω.g → S.E) :
    (∃ D : Derivation S.E L L, S.derivationDef_128 D (S.G.map S.homogeneous (f.restrictScalars S.k) P) =
      fun a => algebraMap S.E L (v a)) ↔ ∃ D : Derivation S.E K K, S.derivationDef_128 D P = fun a => algebraMap S.E K (v a) := by
  exact IntermediateFieldNumberFieldNs20.derivation_alg_hom_iff_lem_2 S f P v

theorem submodule_lin_indep_iff_lem (P : S.G.AuxStruct13 K) : ∃ (m p : ℕ) (e : Fin m → Fin S.ω.g → S.E)
    (lam : Fin p → Fin S.ω.g → S.E), LinearIndependent S.E e ∧
      (∀ v, (∃ D, S.derivationDef_128 D P = fun a => algebraMap S.E K (v a)) ↔ v ∈ Submodule.span S.E (Set.range e)) ∧
      ∀ (M : Type) [Field M] [Algebra S.E M] (v : Fin S.ω.g → M), (∀ i, ∑ a, lam i a • v a = 0) ↔
        v ∈ Submodule.span M (Set.range fun j a => algebraMap S.E M (e j a)) := by
  exact IntermediateFieldNumberFieldNs20.submodule_lin_indep_iff_lem S P

theorem aux_sym_10662 (σ τ : S.E ≃ₐ[S.k] S.E) : S.aux_sym_47 (σ * τ) = S.aux_sym_47 σ * S.aux_sym_47 τ := by
  exact NumberFieldMvpolyNs16.aux_sym_10662 S σ τ

theorem aux_sym_324 : S.aux_sym_47 1 = 1 := by
  exact NumberFieldMvpolyNs16.aux_sym_324 S

theorem ne_zero_of_alg_hom_lem_14 (σ : S.E ≃ₐ[S.k] S.E) (p : S.G.AuxStruct13 S.E) : ∃ j : ℕ, j ≠ 0 ∧ (S.aux_sym_47 σ ^ j) p = p := by
  exact NumberFieldMvpolyNs16.ne_zero_of_alg_hom_lem_14 S σ p

theorem aux_iff_lem_1041 (O : ValuationSubring S.E) {p : S.G.AuxStruct13 S.E} {x} (h : p.AuxNs346 x) :
    S.Integral O p ↔ AuxNs5239 S.ω.Λ O x := by
  exact NumberFieldMvpolyNs16.aux_iff_lem_1041 S O h

theorem AuxNs3413.aux_ne_zero_lem_470 {H₀ H : AddSubgroup (S.G.AuxStruct13 S.E)} (h : S.AuxNs3413 H₀ H) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ p ∈ H, n • p ∈ H₀ := by
  exact NumberFieldMvpolyNs16.AuxNs3413.aux_ne_zero_lem_470 S h

end AuxNs3019.AuxNs3294.AuxNs1802
