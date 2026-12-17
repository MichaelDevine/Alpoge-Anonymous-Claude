import Proofs.Measure.MeasurableMeasureIntegral28
import Proofs.MvPolynomial.MvpolyRingHomAlgHom23

set_option autoImplicit false
noncomputable section
namespace aux_sym_10601.T
open MvPolynomial Filter AuxNs5946 aux_sym_10601.A
open aux_sym_10583 (aux_sym_407 aux_sym_79 aux_sym_138 Over auxDef_1495)

section
variable {Ω k ι : Type} [Field Ω] [Algebra ℂ Ω] [Field k] [Algebra ℂ k] {O : ValuationSubring Ω} (ρ : O →+* k)
def aux_sym_4644 : Prop := Function.Surjective ρ ∧ (∀ a, ρ a = 0 ↔ O.valuation a < 1) ∧ ∀ c : ℂ, ∃ h : algebraMap ℂ Ω c ∈ O, ρ ⟨_, h⟩ = algebraMap ℂ k c
def aux_sym_5292 (y : ι → Ω) (j : ι) (z : ι → k) : Prop := y j ≠ 0 ∧ ∃ h : ∀ i, y i / y j ∈ O, z = fun i => ρ ⟨_, h i⟩
end
def AuxNs3175 : Prop := ∀ (Ω : Type) [Field Ω] [Algebra ℂ Ω] (O : ValuationSubring Ω), (Over ℂ O → ∃ (k : Type) (_ : Field k) (_ : Algebra ℂ k) (ρ : O →+* k), aux_sym_4644 ρ) ∧
  ∀ (k ι : Type) [Field k] [Algebra ℂ k] [Fintype ι] (ρ : O →+* k), aux_sym_4644 ρ → (∀ y : ι → Ω, y ≠ 0 → ∃ j z, aux_sym_5292 ρ y j z) ∧ ∀ y : ι → O, auxDef_1495 O (fun i => (y i : Ω)) (aux_sym_407 ℂ (ρ ∘ y)) ∧
    ∀ P : aux_sym_360 ι, ∃ h : aeval (fun i => (y i : Ω)) P ∈ O, ρ ⟨_, h⟩ = aeval (ρ ∘ y) P
def auxDef_3002 : Prop := ∀ (W : W.aux_sym_7815) (O : W.V) (k : Type) [Field k] [Algebra ℂ k] (ρ : O →+* k) d d' (C : aux_sym_10149 d) (C' : aux_sym_10149 d') y y' j j' z z' a a' b (c c' : W.Ω), 2 ≤ d → 2 ≤ d' → aux_sym_10601.W.AuxNs235 O →
  aux_sym_4644 ρ → 0 < b → C.J ≤ aux_sym_407 ℂ y → C'.J ≤ aux_sym_407 ℂ y' → ⇑(W.s ^ b) ∘ y = c • aux_sym_333 C.F a y → ⇑(W.s ^ b) ∘ y' = c' • aux_sym_333 C'.F a' y' → aux_sym_5292 ρ y j z → aux_sym_5292 ρ y' j' z' →
    C.J ≤ aux_sym_407 ℂ z ∧ aux_sym_5289 y y' ≤ aux_sym_5289 (aux_sym_333 C.F a y) (aux_sym_333 C'.F a' y') ∧ (∀ n, aux_sym_5289 y y' ≤ aux_sym_5289 (aux_sym_333 C.F (a * n) z) (aux_sym_333 C'.F (a' * n) z')) ∧ ∀ g ∉ aux_sym_5289 y y', ∃ n, g ∉ aux_sym_5289 (aux_sym_333 C.F (a * n) z) (aux_sym_333 C'.F (a' * n) z')
def auxDef_14177 : Prop := algHomComplexAevalDef_4 → auxDef_8510 → AuxNs3175 → auxDef_3002
def ringHomComplexDef_6 : Prop := ∀ (W : W.aux_sym_7815) (O : W.V) (k : Type) [Field k] [Algebra ℂ k] (ρ : O →+* k) d (C : aux_sym_10149 d) y j z (K : W.F) (n : ℕ), 2 ≤ d → aux_sym_10601.W.AuxNs235 O → aux_sym_4644 ρ → aux_sym_4126 W C y → aux_sym_5292 ρ y j z →
  aux_sym_10601.W.AuxStruct325 K → aux_sym_10601.W.aux_decl_224 (aux_sym_138 y) = K → aux_sym_10601.W.aux_sym_9049 O K n → aux_sym_79 ℂ (aux_sym_138 z) = n ∧ aux_sym_79 ℂ (aux_sym_138 y) = aux_sym_10601.W.aux_sym_7125 K
def auxDef_13371 : Prop := W.auxDef_229 → aux_sym_2308 → auxDef_144 → complexDef_161 → auxDef_8510 → AuxNs3175 → auxDef_3002 → ringHomComplexDef_6
def complexDef_196 : Prop := ∀ N d (f : AuxNs1847 ℂ N d) Y a j M (θ : AuxNs1847 ℂ M (d ^ j)) B (H : AuxNs70 θ B) A (Ω k : Type) [Field Ω] [Algebra ℂ Ω] [Field k] [Algebra ℂ k]
  (x : Fin (N + 1) → Ω) (c : Fin (M + 1) → Ω) (x' : Fin (N + 1) → k) (c' : Fin (M + 1) → k), 2 ≤ d → 1 ≤ j → AuxNs4790 Y → Std H → aux_sym_6157 H → x ≠ 0 → c ≠ 0 → x' ≠ 0 → c' ≠ 0 →
  auxDef_250 c = B → auxDef_250 x' = f.aux_sym_387^[a] '' Y → aux_sym_9507 (aux_sym_138 x) (aux_sym_138 c) → aux_sym_79 ℂ (aux_sym_138 x') + aux_sym_79 ℂ (aux_sym_138 c) = aux_sym_79 ℂ (aux_sym_138 c') + aux_sym_79 ℂ (aux_sym_138 x) → complexDef_386 A θ (auxDef_250 c') → aux_sym_5289 x c ≤ aux_sym_5289 (aux_sym_333 f.F j x) (aux_sym_333 θ.F 1 c) →
  (∀ n, aux_sym_5289 x c ≤ aux_sym_5289 (aux_sym_333 f.F (j * n) x') (aux_sym_333 θ.F (1 * n) c')) → (∀ g ∉ aux_sym_5289 x c, ∃ n, g ∉ aux_sym_5289 (aux_sym_333 f.F (j * n) x') (aux_sym_333 θ.F (1 * n) c')) → complexDef_347 f Y
def auxDef_13260 : Prop := auxDef_2037 → aux_sym_7685 → auxDef_144 → algHomComplexAevalDef_4 → complexDef_161 → auxDef_8510 → complexFrequentlyAevalDef_2 → AuxNs488 → finrankComplexDef → complexDef_196
def auxDef_4273 : Prop := ∀ H, W.auxDef_9893 H
def auxDef_13092 : Prop := aux_sym_3208 → AuxNs3028 → complexDef_322 → complexDef_654 → auxDef_13116 → aux_sym_7685 → auxDef_8510 → complexFrequentlyAevalDef_2 → AuxNs3175 → auxDef_3002 → ringHomComplexDef_6 → complexDef_196 → auxDef_4273

structure AuxStruct184 : Prop where
  (aux_sym_9338 : A.aux_sym_3208) (aux_sym_9449 : A.integrableIntegralMatrixDef) (ht : A.aux_sym_6091) (hh : A.aux_decl_241) (dom : A.AuxNs3028) (aux_decl_809 : A.auxDef_9379) (aux_lem_31975 : A.intermediateFieldComplexAevalDef) (aux_sym_7269 : A.auxDef_10264) (aux_sym_10069 : A.auxDef_4962) (h_step_52348 : A.ringHomComplexDef_57) (fin : A.auxDef_5734) (mu : A.aux_sym_9311) (aux_sym_6015 : A.auxDef_2013) (h_step_7595 : A.ringHomComplexEvalDef_4) (aux_sym_3681 : A.auxDef_11946)
  (free : A.auxDef_595) (cs : A.aux_sym_2308) (auxDef_3697 : A.complexDef_322) (aux_sym_5317 : A.complexDef_654) (aux_lem_4087 : A.auxDef_13116) (h_step_9475 : A.auxDef_607) (rk : A.aux_sym_8642) (pre : A.auxDef_5738) (aux_sym_1771 : A.aux_sym_9258) (aux_sym_6753 : A.auxDef_11976) (h_step_43874 : A.auxDef_2037) (rat : A.auxDef_4220)
  (dim : V.auxDef_10271) (aux_sym_10829 : V.auxDef_4442) (aux_sym_7869 : V.auxDef_10196) (aux_sym_640 : V.linearMapComplexDef_29) (aux_sym_8633 : V.aux_sym_4436) (cone : V.auxDef_10560) (aux_sym_4646 : K.auxDef_1415) (chain : K.auxDef_1889) (aux_sym_8948 : K.matrixComplexNormDef_3) (aux_sym_9440 : K.aux_sym_10643) (one : K.aux_sym_605)
  (aux_sym_4369 : Z.aux_sym_3121) (conn : Z.auxDef_13077) (h_step_797 : Z.mvpolyComplexFilterDef) (glue : Z.auxDef_9209) (jac : Z.auxDef_6107) (mod : W.auxDef_229)
structure AuxStruct329 : Prop where
  (hk : integrableIntegralMatrixDef → aux_decl_241 → aux_sym_7685) (frob : integrableIntegralMatrixDef → complexDef_568) (pow : aux_sym_3208 → auxDef_12860) (lin : auxDef_8005) (aux_sym_2461 : auxDef_2188) (h_step_22198 : auxDef_12175) (gp : auxDef_144) (inj : aux_sym_3208 → AuxNs3028 → auxDef_3965) (aux_sym_7976 : auxDef_11270) (aux_sym_3067 : auxDef_144 → finrankLinearMapIdealDef)
  (trans : aux_sym_3208 → AuxNs3028 → ringHomComplexDef_57 → auxDef_144 → Z.auxDef_13077 → auxDef_6446) (aux_sym_10041 : aux_sym_3208 → integrableIntegralMatrixDef → idealEventuallyFilterDef_2) (aux_lem_22144 : aux_sym_3208 → polyAlgHomComplexDef_4) (copy : algHomDef_239) (mat : prodDef_50) (aux_sym_7565 : Z.aux_sym_3121 → Z.auxDef_13077 → auxDef_11963) (ql : AuxNs300) (aux_sym_6938 : auxDef_2474)
  (aux_lem_4469 : complexDerivNormDef) (aux_sym_1028 : auxDef_2790) (h_step_15908 : submoduleLinearMapNormDef) (proj : auxDef_3720) (h_step_42315 : finrankSubmoduleLinearMapDef_4) (h_step_33961 : auxDef_144 → algHomComplexAevalDef_4) (h_step_28866 : auxDef_1504) (aux_sym_2025 : aux_sym_3208 → aux_decl_241 → auxDef_9379 → intermediateFieldComplexAevalDef → auxDef_8510)
  (aux_sym_1801 : aux_sym_3208 → AuxNs3028 → auxDef_144 → algHomComplexAevalDef_4 → auxDef_6446 → auxDef_8510 → V.auxDef_10271 → complexFrequentlyAevalDef_2) (aux_sym_10752 : aux_sym_3208 → AuxNs3028 → auxDef_144 → algHomComplexAevalDef_4 → auxDef_6446 → V.auxDef_10271 → AuxNs488)
structure AuxStruct271 : Prop where
  (aux_sym_4024 : auxDef_4664) (face : auxDef_5799) (h_step_11040 : auxDef_6427) (h_step_9459 : auxDef_7237) (aux_sym_9317 : auxDef_7124) (aux_lem_25251 : auxDef_6613) (aux_sym_9845 : auxDef_12730) (aux_sym_6332 : auxDef_8676) (aux_sym_6162 : auxDef_12491) (inv : auxDef_12140) (h_step_42833 : auxDef_10408)
  (ld : auxDef_9708) (h_step_55232 : auxDef_8057) (supp : auxDef_2555) (h_step_33194 : auxDef_13914) (aux_sym_2774 : auxDef_9819) (h_step_17393 : auxDef_11040) (aux_lem_3051 : auxDef_9699) (aux_sym_8353 : auxDef_4978) (aux_lem_29567 : auxDef_13013) (ideal_le_lem_5 : auxDef_449) (aux_sym_6437 : auxDef_4504) (h_step_49021 : auxDef_10689)
  (aux_sym_7793 : auxDef_11844) (finj : auxDef_4070) (h_step_14881 : auxDef_7217) (vert : auxDef_6102) (h_step_17191 : auxDef_6704) (aux_sym_1853 : auxDef_9296) (aux_sym_4440 : auxDef_2545) (aux_sym_9502 : auxDef_8628) (sec : auxDef_4757) (cls : auxDef_12563) (aux_sym_7916 : auxDef_4338)
  (tor : auxDef_12626) (h_step_22556 : auxDef_2383) (aux_sym_6464 : auxDef_11335) (res : AuxNs3175) (pair : auxDef_14177) (h_step_13087 : auxDef_13371) (aux_sym_3747 : auxDef_13260) (gamma : auxDef_13092)
theorem aux_sym_6674 (G : AuxStruct184) (a : AuxStruct329) (b : AuxStruct271) : finrankSubmoduleComplexDef_2 ∧ complexDef_643 ∧ finrankComplexDef ∧ auxDef_4273 := by
  have hk := a.hk G.aux_sym_9449 G.hh
  have aux_sym_2461 := a.aux_sym_2461 G.aux_sym_9338 G.aux_sym_9449 hk (a.lin G.aux_sym_9338 G.aux_sym_9449 hk (a.frob G.aux_sym_9449) (a.pow G.aux_sym_9338))
  have gp := a.gp
  have inj := a.inj G.aux_sym_9338 G.dom
  have aux_sym_3067 := a.aux_sym_3067 gp
  have trans := a.trans G.aux_sym_9338 G.dom G.h_step_52348 gp G.conn
  have aux_sym_7565 := a.aux_sym_7565 G.aux_sym_4369 G.conn
  have h_step_33961 := a.h_step_33961 gp
  have h_step_28866 := a.h_step_28866 gp h_step_33961
  have aux_sym_2025 := a.aux_sym_2025 G.aux_sym_9338 G.hh G.aux_decl_809 G.aux_lem_31975
  have aux_sym_1801 := a.aux_sym_1801 G.aux_sym_9338 G.dom gp h_step_33961 trans aux_sym_2025 G.dim
  have aux_sym_4024 := b.aux_sym_4024 G.cone
  have face := b.face G.aux_sym_9449 hk G.cone
  have h_step_11040 := b.h_step_11040 G.aux_sym_3681 G.h_step_9475 G.aux_sym_8633 aux_sym_4024
  have h_step_9459 := b.h_step_9459 G.aux_sym_3681 G.h_step_9475 G.aux_sym_8633 G.cone aux_sym_4024
  have aux_sym_9845 := b.aux_sym_9845 aux_sym_4024 (b.aux_lem_25251 G.aux_sym_6753 G.aux_sym_7869 aux_sym_4024)
  have aux_sym_6332 := b.aux_sym_6332 G.cone a.h_step_15908 aux_sym_4024 face h_step_11040 aux_sym_9845
  have aux_sym_6162 := b.aux_sym_6162 G.h_step_52348 gp aux_sym_4024 aux_sym_6332
  have inv := b.inv G.aux_sym_10829 aux_sym_4024
  have h_step_42833 := b.h_step_42833 G.aux_sym_9449 G.hh hk (a.aux_sym_7976 G.aux_sym_9338 G.aux_sym_9449 G.ht G.aux_decl_809 G.aux_lem_31975 hk gp inj) aux_sym_4024 face aux_sym_9845
  have ld := b.ld G.aux_sym_3681 G.aux_sym_4646 G.chain G.aux_sym_8948 G.aux_sym_9440 G.h_step_797 G.glue a.ql h_step_11040
  have h_step_55232 := b.h_step_55232 G.aux_sym_10069 G.mu G.one G.aux_sym_8948 G.aux_sym_9440
  have supp := b.supp G.aux_sym_9338 G.h_step_52348 G.aux_decl_809 G.aux_sym_7269 G.aux_sym_10069 G.h_step_7595 G.jac gp aux_sym_7565 a.aux_sym_6938 aux_sym_4024 aux_sym_6162 inv ld
  have h_step_33194 := b.h_step_33194 G.aux_sym_9338 aux_sym_7565 aux_sym_4024 inv
  have aux_sym_2774 := b.aux_sym_2774 G.aux_sym_10829 aux_sym_4024 h_step_33194
  have aux_sym_8353 := b.aux_sym_8353 G.aux_sym_9338 G.h_step_52348 G.aux_decl_809 G.aux_sym_7269 G.aux_sym_10069 G.fin G.h_step_7595 hk gp h_step_55232 aux_sym_6162 h_step_42833 (b.h_step_17393 G.aux_sym_9338 G.dom G.aux_lem_31975 gp inj aux_sym_3067 trans aux_sym_4024 aux_sym_9845 aux_sym_2774) (b.aux_lem_3051 G.aux_sym_9338 gp aux_sym_3067 a.aux_sym_6938 ld aux_sym_2774)
  have h_step_49021 := b.h_step_49021 hk gp aux_sym_1801 aux_sym_9845 aux_sym_8353 (b.aux_lem_29567 G.aux_sym_9338 G.aux_sym_10829 aux_sym_3067 aux_sym_4024 h_step_33194) (b.ideal_le_lem_5 G.rat G.dim G.aux_sym_10829 G.aux_sym_7869 aux_sym_4024)
    (b.aux_sym_6437 G.hh hk G.aux_sym_640 G.cone a.proj face h_step_11040 (b.aux_sym_9317 G.aux_sym_3681 aux_sym_4024 h_step_11040) h_step_42833)
  have aux_sym_7793 := b.aux_sym_7793 G.aux_sym_9338 G.dom inj aux_sym_1801 aux_sym_4024 aux_sym_9845
  have finj := b.finj G.aux_sym_9338 G.aux_decl_809 G.aux_lem_31975 G.fin hk gp face
  have vert := b.vert gp aux_sym_2461 a.copy a.mat (b.h_step_14881 G.aux_sym_9338 G.dom G.aux_sym_9449 G.free hk gp aux_sym_4024 face finj)
  have aux_sym_1853 := b.aux_sym_1853 G.aux_sym_9338 G.h_step_52348 G.aux_sym_9449 G.hh hk gp G.cone (a.aux_sym_10041 G.aux_sym_9338 G.aux_sym_9449) aux_sym_4024 (b.h_step_17191 G.aux_sym_9338 G.h_step_52348 G.h_step_43874 G.cone trans aux_sym_1801 aux_sym_4024 h_step_9459)
  have aux_sym_9502 := b.aux_sym_9502 G.aux_sym_9338 G.aux_decl_809 G.aux_lem_31975 hk gp h_step_55232 aux_sym_7793 aux_sym_1853 (b.aux_sym_4440 G.aux_sym_9338 G.dom G.aux_decl_809 G.aux_lem_31975 G.aux_sym_6015 hk gp trans aux_sym_1801 aux_sym_4024 face h_step_55232 supp aux_sym_7793)
  have sec := b.sec G.aux_sym_9338 G.dom G.aux_sym_8633 (a.aux_lem_22144 G.aux_sym_9338) (a.aux_sym_1028 a.aux_lem_4469) aux_sym_1801 aux_sym_4024 h_step_9459 aux_sym_9502
  have aux_sym_6464 := b.aux_sym_6464 G.aux_sym_9338 G.h_step_43874 G.rk G.pre G.dim G.aux_sym_10829 G.cone hk gp a.h_step_42315 aux_sym_1801 aux_sym_4024 (b.cls G.cone aux_sym_4024) (b.aux_sym_7916 G.aux_sym_9338 G.dom G.cone aux_sym_1801 aux_sym_4024)
    (b.tor G.aux_sym_9338 G.aux_sym_9449 G.hh G.aux_sym_1771 hk G.cone aux_sym_1801 face finj) (b.h_step_22556 G.aux_sym_9338 G.dom hk gp aux_sym_1801 aux_sym_4024 face h_step_49021 aux_sym_7793 vert sec)
  have pair := b.pair h_step_33961 aux_sym_2025 b.res
  exact ⟨a.h_step_22198 aux_sym_2461, aux_sym_6332, aux_sym_6464, b.gamma G.aux_sym_9338 G.dom G.auxDef_3697 G.aux_sym_5317 G.aux_lem_4087 hk aux_sym_2025 aux_sym_1801 b.res pair (b.h_step_13087 G.mod G.cs gp h_step_28866 aux_sym_2025 b.res pair)
    (b.aux_sym_3747 G.h_step_43874 hk gp h_step_33961 h_step_28866 aux_sym_2025 aux_sym_1801 (a.aux_sym_10752 G.aux_sym_9338 G.dom gp h_step_33961 trans G.dim) aux_sym_6464)⟩
end aux_sym_10601.T
