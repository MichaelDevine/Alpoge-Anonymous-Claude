import Proofs.Measure.MeasurableMeasureIntegralDefs3
import Proofs.IntermediateField.IntermediateFieldMvpolyIdeal10
import Proofs.Measure.MeasurableMeasureIntegral12

set_option autoImplicit false
noncomputable section
namespace aux_sym_10601.A
open MvPolynomial MeasureTheory Filter aux_sym_10583
open AuxNs2240.aux_sym_995 (AuxStruct114 aux_decl_194)
def aux_sym_8668 (τ : AuxNs120) (S S' : aux_sym_10109 ℂ) (e : S.ι ≃ S'.ι) : Prop := S'.d = S.d ∧ S'.n = S.n ∧ S'.I = (mvpolyIdealRingHomDef_16 τ S.I).map (rename e : S.R →ₐ[ℂ] S'.R) ∧
  ∀ i, S'.F (e i) = rename e (aux_sym_8248 τ S.F i)
def idealComplexEventuallyDef (A : aux_sym_6599) {ι I : Type} (p : Ideal (aux_sym_360 ι)) (S : I → aux_sym_10109 ℂ) (s : ∀ i, (S i).ι → aux_sym_360 ι) : Prop :=
  ∀ ε > (0 : ℝ), ∃ᶠ x in gen p, ∀ i, ∀ᶠ l in atTop, A.h ((S i).aux_sym_387^[l] (ev (s i) x)) ≤ ε * (S i).d ^ l
def auxDef_1430 : Prop := ∀ (A : aux_sym_6599) (W : W.aux_sym_7815) (O : W.V) (K : W.F) (m : aux_sym_10601.W.aux_sym_6412 W.s W.d K), aux_sym_10601.W.AuxNs235 O → aux_sym_10601.W.complexEventuallyFilterDef_8 (fun _ _ x => A.h x) O m →
  (K = ⊤ → aux_sym_10601.W.aux_sym_270 (fun _ _ x => A.h x) O) ∧ ∀ D, aux_sym_10601.W.auxDef_2239 O m.y D → ∀ n (K' : Fin n → W.F) (m' : ∀ i, aux_sym_10601.W.aux_sym_6412 W.s W.d (K' i)) (P : ∀ i, (m' i).S.ι → m.S.R),
    (∀ i, (∃ e, ∀ j, (P i j).IsHomogeneous e) ∧ (∃ j, P i j ∉ D) ∧ ∃ c : W.Ω, (m' i).y = c • fun j => aeval m.y (P i j)) → idealComplexEventuallyDef A D (fun i => (m' i).S) P
def auxDef_2223 : Prop := ∀ A : aux_sym_6599, W.AuxNs189 fun _ _ x => A.h x
def complexDef_491 : Prop := ∀ (A : aux_sym_6599) (S : aux_sym_10109 ℂ) o r (p : Ideal S.R), S.I ≤ p → Z.aux_sym_10993 r p o → (∀ a, ∀ b > 0, ⨅ j, S.push^[a + b * j] p = S.I) →
  idealComplexEventuallyDef A p (fun _ : Unit => S) (fun _ => X) → ∀ᵐ τ ∂A.P, ∀ S' e G, aux_sym_8668 τ S S' e → AuxStruct114 S' G → Z.aux_sym_10952 S' G (e o) r ((mvpolyIdealRingHomDef_16 τ p).map (rename e : S.R →ₐ[ℂ] S'.R))
def ringHomComplexNnrealDef : Prop := auxDef_8334 fun ι _ p r => ∀ (A : aux_sym_6599) (I : Type) [Fintype I] (S : I → aux_sym_10109 ℂ) (s : ∀ i, (S i).ι → aux_sym_360 ι) (σ : aux_sym_360 ι) (i₀ : I), σ ∉ p → (∃ D, ∀ i, ∃ a > 0, (S i).d ^ a = D) →
  (∀ i, ∀ x ∈ aux_sym_1908 p, eval x σ ≠ 0 → ev (s i) x ∈ aux_decl_194 (S i)) → aux_sym_6058 p (s i₀) → idealComplexEventuallyDef A p S s → ∀ᵐ τ ∂A.P, ∀ (S' : I → aux_sym_10109 ℂ) (e : ∀ i, (S i).ι ≃ (S' i).ι)
    (G : ∀ i, ((S' i).ι → ℂ) → ℝ), (∀ i, aux_sym_8668 τ (S i) (S' i) (e i) ∧ AuxStruct114 (S' i) (G i)) → let Y := {x ∈ aux_sym_1908 (mvpolyIdealRingHomDef_16 τ p) | eval x (map (τ : ℂ →+* ℂ) σ) ≠ 0}
      let u := fun i x => G i (ev (aux_sym_8248 τ (s i)) x ∘ (e i).symm)
      ∀ φ : Fin r → I, ∃ c : NNReal, Z.aux_sym_3795 Y (u ∘ φ) = c • Z.aux_sym_3795 Y fun _ : Fin r => u i₀
def complexAevalEvalDef {N d : ℕ} (f : AuxNs5946.AuxNs1847 ℂ N d) (Y : Set (Fin (N + 1) → ℂ)) (W : W.aux_sym_7815) (O : W.V) (a b : ℕ) (x : Fin (N + 1) → W.Ω) : Prop :=
  0 < b ∧ W.d = d ^ b ∧ aux_sym_10601.W.aux_decl_224 (aux_sym_138 x) = ⊤ ∧ (∃ c : W.Ω, W.s ∘ x = c • (fun w i => aeval w (f.F i))^[b] x) ∧ aux_sym_10601.W.AuxNs235 O ∧
    ∃ D, aux_sym_10601.W.auxDef_2239 O x D ∧ ∀ e (P : aux_sym_360 (Fin (N + 1))), P.IsHomogeneous e → (P ∈ D ↔ ∀ y ∈ f.aux_sym_387^[a] '' Y, eval y P = 0)
def complexDef_322 : Prop := ∀ N d (f : AuxNs5946.AuxNs1847 ℂ N d) Y, 2 ≤ d → AuxNs5946.AuxNs4790 Y → ∃ W O a b x, complexAevalEvalDef f Y W O a b x
def aux_sym_4126 {d : ℕ} (W : W.aux_sym_7815) (C : aux_sym_10149 d) (y : C.κ → W.Ω) : Prop := y ≠ 0 ∧ C.J ≤ aux_sym_407 ℂ y ∧ ∃ a b, 0 < a ∧ d ^ a = W.d ^ b ∧ ∃ c : W.Ω, ⇑(W.s ^ b) ∘ y = c • (fun w i => aeval w (C.F i))^[a] y
def auxDef_13116 : Prop := ∀ (A : aux_sym_6599) (W : W.aux_sym_7815) (O : W.V) d d' (C : aux_sym_10149 d) (C' : aux_sym_10149 d') y y', 2 ≤ d → 2 ≤ d' → aux_sym_10601.W.AuxNs235 O → aux_sym_4126 W C y → aux_sym_4126 W C' y' → aux_sym_138 y' ⊆ aux_sym_10601.W.aux_decl_224 (aux_sym_138 y) →
  ∀ j j' D, y j ≠ 0 → y' j' ≠ 0 → auxDef_1495 O (Sum.elim (y · / y j) (y' · / y' j')) D → ∃ c : ℝ, ∀ δ > 0, ∀ᶠ z in gen D, aux_sym_260 A C' (z ∘ .inr) ≤ c * aux_sym_260 A C (z ∘ .inl) + δ
def aux_sym_2308 : Prop := ∀ S : aux_sym_10109 ℂ, (∀ x ∈ aux_sym_1908 S.I, ∀ c : ℂ, c • x ∈ aux_sym_1908 S.I) ∧ Set.MapsTo (ev S.F) (aux_sym_1908 S.I) (aux_sym_1908 S.I) ∧ (∀ x ∈ aux_sym_1908 S.I, ev S.F x = 0 → x = 0) ∧
  ∀ G, AuxStruct114 S G → ∀ x ∈ aux_decl_194 S, G x = aux_sym_8744 S.F S.d x
def auxDef_9372 : Prop := aux_sym_3208 → AuxNs3028 → integrableIntegralMatrixDef → aux_decl_241 → aux_sym_2308 → auxDef_13116 → auxDef_1430
def complexDef_654 : Prop := ∀ (A : aux_sym_6599) N d (f : AuxNs5946.AuxNs1847 ℂ N d) Y W O a b x, 2 ≤ d → AuxNs5946.AuxNs4790 Y → complexDef_386 A f Y → complexAevalEvalDef f Y W O a b x → aux_sym_10601.W.aux_sym_270 (fun _ _ x => A.h x) O
def auxDef_8340 : Prop := aux_sym_3208 → AuxNs3028 → integrableIntegralMatrixDef → aux_decl_241 → aux_sym_2308 → auxDef_13116 → complexDef_654
def ringHomComplexEvalDef_4 : Prop := auxDef_2564 fun A _ _ _ _ d p r C s => ∀ δ σ μ, σ ∉ p → (∀ i, ∀ x ∈ aux_sym_1908 p, eval x σ ≠ 0 → ev (s i) x ≠ 0) → aux_sym_6058 p (aux_sym_4751 C s 0) → AuxNs5324 (aux_sym_251 p (aux_sym_4751 C s 0)) r δ →
  idealComplexTendstoDef A p (aux_sym_10448 A p C s) μ → ∀ᵐ τ ∂A.P, let Y := {x ∈ aux_sym_1908 (mvpolyIdealRingHomDef_16 τ p) | eval x (map (τ : ℂ →+* ℂ) σ) ≠ 0}; let u := fun i z => aux_sym_8744 (aux_sym_8248 τ (C i).F) d (ev (aux_sym_8248 τ (s i)) z)
    Z.aux_sym_384 r Y ∧ (∀ i, Z.aux_sym_5128 Y (u i)) ∧ (Z.aux_sym_3795 Y fun (_ : Fin r) z => ∑ i, u i z) = δ • μ τ
def auxDef_11151 : Prop := ∀ (ι : Type) [Fintype ι] (F : ι → aux_sym_360 ι) (p : Ideal (aux_sym_360 ι)) o, ∃ c, ∀ n, idealSubfieldComplexDef c ((Ideal.comap (bind₁ F))^[n] p ⊔ .span {X o - 1})
def idealFrequentlyFilterDef : Prop := ∀ (A : aux_sym_6599) d (C : aux_sym_10149 d) o r N (p : Ideal (aux_sym_360 C.κ)), 2 ≤ d → Z.aux_sym_10993 r p o → Z.aux_sym_10993 N C.J o → (∀ a, ∀ b > 0, ⨅ j, (Ideal.comap (bind₁ C.F))^[a + b * j] p = C.J) →
  (∀ ε > 0, ∃ᶠ x in gen p, aux_sym_260 A C x < ε) → ∀ᵐ τ ∂A.P, let G := aux_sym_8744 (aux_sym_8248 τ C.F) d
    let μ := fun r p => (Z.aux_sym_3795 (Z.aux_sym_120 (mvpolyIdealRingHomDef_16 τ p) o) (fun _ : Fin r => G) Set.univ)⁻¹ • Z.aux_sym_3795 (Z.aux_sym_120 (mvpolyIdealRingHomDef_16 τ p) o) fun _ : Fin r => G
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ K.measureIntegralTendstoDef Set.univ atTop
      (fun M => (φ M : ENNReal)⁻¹ • ∑ n ∈ Finset.range (φ M), (μ r p).map fun x => Z.aux_sym_10648 o ((ev (aux_sym_8248 τ C.F))^[n] x)) (μ N C.J)
def auxDef_1056 : Prop := aux_sym_3208 → AuxNs3028 → integrableIntegralMatrixDef → aux_decl_241 → auxDef_10264 → intermediateFieldComplexAevalDef → auxDef_4962 → auxDef_3463 → aux_sym_9311 → auxDef_2013 → auxDef_13518 → ringHomComplexEvalDef_4 → auxDef_11151 → K.aux_sym_605 → K.aux_sym_10643 → K.matrixComplexNormDef_3 → idealFrequentlyFilterDef
def auxDef_6184 : Prop := aux_sym_3208 → integrableIntegralMatrixDef → aux_decl_241 → ringHomComplexDef_57 → aux_sym_2308 → K.aux_sym_10643 → Z.complexDef_522 → idealFrequentlyFilterDef → complexDef_491
def tendstoNhdsFilterDef_5 : Prop := ∀ d (C : aux_sym_10149 d), 2 ≤ d → ∀ a > 0, ∃ F : C.κ → aux_sym_360 C.κ, (∀ k, (F k).IsHomogeneous (d ^ a)) ∧ (∀ τ, ev (aux_sym_8248 τ F) = (ev (aux_sym_8248 τ C.F))^[a]) ∧
  ∀ x ∈ aux_sym_1908 C.J, x ≠ 0 → (∀ τ : AuxNs120, aux_sym_8744 (aux_sym_8248 τ F) (d ^ a) (τ ∘ x) = aux_sym_8744 (aux_sym_8248 τ C.F) d (τ ∘ x)) ∧
    ∀ A : aux_sym_6599, Tendsto (fun l => A.h ((ev F)^[l] x) / (d ^ a : ℕ) ^ l) atTop (nhds (aux_sym_260 A C x))
def auxDef_3384 : Prop := tendstoNhdsFilterDef_5 → ringHomComplexDef_57 → aux_sym_3208 → integrableIntegralMatrixDef → aux_decl_241 → auxDef_9379 → auxDef_4962 → auxDef_5734 → aux_sym_9311 → aux_sym_2308 → ringHomComplexEvalDef_4 → K.aux_sym_605 → K.aux_sym_10643 → K.matrixComplexNormDef_3 → K.measureComplexNnrealDef → Z.auxDef_9209 → ringHomComplexNnrealDef
end aux_sym_10601.A
