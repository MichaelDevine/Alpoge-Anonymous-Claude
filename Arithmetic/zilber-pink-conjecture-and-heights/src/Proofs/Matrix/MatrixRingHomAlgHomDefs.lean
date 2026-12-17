import Proofs.NumberField.NumberFieldMvpolyMatrix120
import Proofs.MvPolynomial.MvpolyPolyMatrix209

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2206
open Matrix aux_sym_6671.AuxNs6498 aux_sym_1752
open aux_sym_4702 (aux_sym_6157 AuxNs895 Is)

structure aux_sym_5232 {D : AuxStruct54} {C : D.AuxNs171} {s : AuxNs38} {K : aux_sym_6424} {T : aux_sym_6157} (o : AuxNs895 T D) (m : T.aux_sym_6412) (ε : m.κ ≃ Fin (C.r 3)) (W : aux_sym_1752 D C s K)
    (ψ : W.F ≃+* T.F) : Prop where
  is : Is o 1 C 3 m ∧ AuxNs3532.aux_sym_9993 C o m ε ∧ W.k = T.k
  cs : ∀ c, T.φ (ψ (algebraMap _ _ c)) = AuxNs64.aux_decl_458 T c
  ev : ∀ x a z, W.aux_sym_9184 (o.pr x) a z ↔ aux_sym_7961.Val ⊥ x (ψ a) z
  pi : ∀ g a, T.φ (ψ (W.π (o.mat g) a)) = T.ext (T.ρ g⁻¹).toRingEquiv (T.φ (ψ a))
  aux_sym_10622 : ∀ g l, T.φ (ψ (W.ζ (o.mat g) l)) * T.ι T.ν = T.ι (T.ρ g⁻¹ (m.z (ε.symm l)))
def aux_decl_752 (Q : ∀ {D : AuxStruct54} {C : D.AuxNs171} {s : AuxNs38} {K : aux_sym_6424} {T : aux_sym_6157} (_ : AuxNs895 T D) (m : T.aux_sym_6412) (_ : m.κ ≃ Fin (C.r 3)) (W : aux_sym_1752 D C s K)
    (_ : W.F ≃+* T.F) {l : ℕ} (H : aux_sym_7836.AuxNs4060 s.N l) (N : ℕ), (W.AuxNs5052 H N → W.AuxNs5052 H N) → Prop) : Prop :=
  ∀ D C s K T o m ε W ψ l H N, aux_sym_5232 o m ε W ψ → @Q D C s K T o m ε W ψ l H N id
def auxDef_4049 : Prop := aux_decl_752 fun {D _ _ _ T} o m ε W ψ _ _ _ _ => ∀ (V : ValuationSubring ℂ) i, W.ζ 1 i ≠ 0 → ∀ a,
  (a ∈ W.Z V.toSubring i ↔ ∃ j, ∃ f ∈ m.A V ⊤, T.aux_sym_235 j f ∧ T.φ (ψ a) * T.ι (m.z (ε.symm i)) ^ j = T.ι f) ∧
  (a ∈ W.aux_sym_5530 (W.Z V.toSubring i) ↔ ∃ j, ∃ f ∈ m.B V ⊥, T.aux_sym_235 j f ∧ T.φ (ψ a) * T.ι (m.z (ε.symm i)) ^ j = T.ι f) ∧ ∀ M A, AuxNs1460 M →
    aux_sym_7922.AuxNs5727 (D' := D) o 1 M A → (a ∈ W.B V.toSubring M i ↔ ∃ j, ∃ f ∈ m.B V A, T.aux_sym_235 j f ∧ T.φ (ψ a) * T.ι (m.z (ε.symm i)) ^ j = T.ι f)
def AuxNs76 : Prop := aux_decl_752 fun o m ε W _ _ _ _ F => aux_sym_6522 (F · |>.loc) ∧ aux_sym_6522 (F · |>.den) ∧ aux_sym_6522 (F · |>.pull) ∧ aux_sym_6522 (F · |>.val) ∧ aux_sym_6522 (F · |>.aux_sym_7843) ∧
  aux_sym_6522 (F · |>.aux_sym_5190) ∧ aux_sym_6522 (F · |>.reg) ∧ aux_sym_6522 (F · |>.aux_sym_8060) ∧ aux_sym_6522 (F · |>.sep) ∧ aux_sym_6522 (F · |>.free) ∧ aux_sym_6522 (F · |>.aux_sym_2804) ∧ W.aux_sym_6097 o m ε.symm
def aux_sym_10 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) T (o : AuxNs895 T D) m, Is o 1 C 3 m → ∃ K₀ : aux_sym_6424, FiniteDimensional ℚ K₀ ∧ ∀ s K ε (W : aux_sym_1752 D C s K) ψ l
  (H : aux_sym_7836.AuxNs4060 s.N l) N, aux_sym_5232 o m ε W ψ → K₀ ≤ K → aux_sym_6522 (AuxNs5052.act (W := W) (H := H) (N := N)) ∧ aux_sym_6522 (AuxNs5052.aux_sym_10587 (W := W) (H := H) (N := N))
def aux_sym_8971 : Prop := aux_decl_752 fun {D _ _ _ _} o m _ W _ _ _ N F => aux_sym_6522 (F · |>.fin) → aux_sym_6522 (F · |>.gen) → aux_sym_6522 (F · |>.aux_sym_9957) ∧
  ∀ (V : ValuationSubring ℂ) M A, AuxNs1460 M → V.valuation N = 1 → aux_sym_7922.AuxNs5727 (D' := D) o 1 M A → m.aux_sym_9612 V A → W.aux_sym_9612 V.toSubring M
def aux_sym_705 : Prop := aux_decl_752 fun {D _ _ _ _} o m _ W _ _ H N _ => W.AuxNs5052 H N → ∀ p (v : aux_sym_360 p), AuxNs64.AuxStruct77 m v.V p → ¬ p ∣ N → aux_sym_6522 (AuxNs635.aux_sym_2759 (W := W) (N := N) (v := v)) ∧
  ((∀ (M : ℕ) A, M.Coprime p → aux_sym_7922.AuxNs5727 (D' := D) o 1 M A → AuxNs1460 M → m.aux_sym_9612 v.V A) → aux_sym_6522 (AuxNs635.aux_sym_3268 (W := W) (N := N) (v := v)))
def aux_sym_8648 : Prop := aux_sym_7961.auxDef_11751 fun {T D} o m => ∀ (C : D.AuxNs171) ε, Is o 1 C 3 m → AuxNs3532.aux_sym_9993 C o m ε → ∀ (N : ℕ) (K₁ : aux_sym_6424), 0 < N →
  FiniteDimensional ℚ K₁ → ∃ (s : AuxNs38) (l : ℕ) (H : aux_sym_7836.AuxNs4060 s.N l) (μ : Fin l → ℤ) (N₀ : ℕ) (K : aux_sym_6424) (W : aux_sym_1752 D C s K) (ψ : W.F ≃+* T.F),
    AuxNs3532.auxDef_10180 s H μ ∧ N ∣ N₀ ∧ K₁ ≤ K ∧ aux_sym_5232 o m ε W ψ ∧ (∀ p : ℕ, p.Prime → ¬ p ∣ N₀ → ∀ V : ValuationSubring ℂ, V.valuation p < 1 →
      ∀ a ∈ K, V.valuation a < 1 → a / p ∈ V) ∧ ∀ F : W.AuxNs5052 H N₀ → W.AuxNs5052 H N₀, aux_sym_6522 (F · |>.fin) ∧ aux_sym_6522 (F · |>.gen) ∧ aux_sym_6522 (F · |>.aux_sym_5928) ∧
        aux_sym_6522 (F · |>.aux_sym_4369) ∧ aux_sym_6522 (F · |>.aux_sym_7444) ∧ aux_sym_6522 (F · |>.fr) ∧ aux_sym_6522 (F · |>.aux_sym_8474) ∧ aux_sym_6522 (F · |>.hk)
def auxDef_3539 : Prop := aux_sym_7922.auxDef_5076 → aux_sym_7922.auxDef_3080 → aux_sym_7922.auxDef_13006 → aux_sym_7922.primeComplexDef_21 → aux_sym_7922.complexDef_179 → AuxNs64.aux_sym_2654 → aux_sym_3000.finsetSumDef_22 → aux_sym_3000.coprimeDef_26 → aux_sym_3000.AuxNs3633 → aux_sym_3000.aux_sym_10087 → finsetDef_40 → auxDef_3800 → auxDef_4049 → AuxNs76 → aux_sym_10 →
  aux_sym_8971 → aux_sym_705 → aux_sym_8648 → ∀ S, auxDef_8567 S → aux_sym_9571 S

end aux_sym_6671.aux_sym_2206
