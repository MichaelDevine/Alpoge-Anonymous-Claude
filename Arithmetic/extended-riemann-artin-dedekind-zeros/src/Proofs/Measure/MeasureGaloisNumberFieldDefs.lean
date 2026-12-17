module

public import Proofs.Measure.MeasureGaloisNumberField77
public import Proofs.Measure.MeasureGaloisNumberField207
public import Proofs.Measure.MeasureGaloisNumberField204
public import Proofs.Measure.MeasureGaloisNumberFieldDefs11
public import Proofs.Measure.MeasurableMeasureIntegral99
public import Proofs.Measure.MeasurableMeasureGalois2

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace aux_sym_10207

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

structure aux_sym_2318 (β₀ A a : ℝ) (c : ℕ) (B : ℝ) where
  x : ℝ
  η : ℝ
  K : ℕ
  w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L
  sc : AuxStruct286
  h : ℝ
  q : ℕ
  fld_337 : NeZero q
  N : ℕ
  I : ℕ
  aux_sym_7739 : Fin N → Fin I
  start : Fin N → ℕ
  num : Fin N → ℕ
  ψ : Fin N → (L ≃ₐ[ℚ] L) → ℕ → ℕ
  D : ℝ
  J : ∀ ν : Fin N, w.AuxNs3532 sc ((fun _ => q) ν) fun τ' =>
    aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 (auxDef_8130 K (start ν) (ψ ν τ'))) h η
  fld_2507 : x ^ (-a) ≤ η
  fld_1681 : η ≤ 1 / 50
  aux_sym_8422 : (K : ℝ) * η = Real.log x
  aux_sym_4392 : GaloisNumberFieldLogStruct w c B x sc h
  log_fld_26 : x ^ 2 ≤ Real.log q
  aux_sym_1894 : Real.log q ≤ 2 * x ^ 2
  aux_sym_9794 : (N : ℝ) ≤ x ^ a
  aux_sym_4974 : (I : ℝ) ≤ x ^ a
  finset_card_fld : ∀ b, ((Finset.univ.filter fun ν => aux_sym_7739 ν = b).card : ℝ) ≤ x
  fld_838 : ∀ ν τ j, ψ ν τ j ≤ num ν
  num_le : ∀ ν, (num ν : ℝ) ≤ x
  ψ_zero : ∀ ν τ (j : ℕ), β₀ < ((j : ℝ) + 1) * η → ψ ν τ j = 0
  aux_sym_10469 : ∀ ν, (start ν : ℝ) * η + β₀ ≤ Real.log x
  aux_sym_6434 : ∀ ν ν', ν ≠ ν' → aux_sym_7739 ν = aux_sym_7739 ν' → ∀ τ, (∃ j, ψ ν τ j ≠ 0) → (∃ j, ψ ν' τ j ≠ 0) →
    (start ν : ℝ) * η + β₀ < start ν' * η ∨ (start ν' : ℝ) * η + β₀ < start ν * η
  aux_sym_10807 : @AuxNs1108 L _ _ _ w (Fin N) _ _ sc (fun _ => q) (fun _ => fld_337) _ J (x ^ a) D (x ^ (-A))


def algHomExpNnrealDef (c₁ c : ℕ) : Prop :=
  ∀ (w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L) (β : L ≃ₐ[ℚ] L) (sc : AuxStruct286) (g : aux_sym_6503), w.AuxNs5751 c sc g sc.T →
    ∀ (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], AuxNs5949 sc.n a → g.AuxNs4445 a → (∀ m μ, a m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q → (q : ℝ) ≤ Real.exp sc.T →
      Nonempty (w.AuxStruct96 sc.ω β q sc.n a (sc.T ^ c) (g.β * sc.T ^ c) (sc.T ^ c₁)⁻¹ (sc.T ^ (4 * c₁ + 4))⁻¹
        (sc.T ^ c₁)⁻¹)

def algHomExpNnrealDef_2 (w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L) (c₁ c : ℕ) : Prop :=
  ∀ (β : L ≃ₐ[ℚ] L) (sc : AuxStruct286) (g : aux_sym_6503), w.AuxNs5751 c sc g sc.T →
    ∀ (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], AuxNs5949 sc.n a → g.AuxNs4445 a → (∀ m μ, a m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q → (q : ℝ) ≤ Real.exp sc.T →
      Nonempty (w.AuxStruct96 sc.ω β q sc.n a (sc.T ^ c) (g.β * sc.T ^ c) (sc.T ^ c₁)⁻¹ (sc.T ^ (4 * c₁ + 4))⁻¹
        (sc.T ^ c₁)⁻¹)

theorem aux_exists_lem_279 (hH : aux_sym_9833.Field.AuxNs305.expNnrealDef_4 L) (c₁ : ℕ) : ∃ c, algHomExpNnrealDef L c₁ c := hH c₁

variable {L}

structure AuxNs1355 (w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L) (sc : AuxStruct286) (B : ℝ) (aux_sym_2847 : ℕ) (ℛ : AuxNs205 w sc aux_sym_2847 B) (Z : ℝ)
    (cp : FinsetStruct w.toExt) (p : aux_sym_360 L) (S : AuxNs2966 w.toAuxStruct6 cp p) where
  aux_sym_10850 : 5 ≤ (p.1.P : ℕ)
  pow_le : ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D ≤ Z
  aux_sym_2504 : L ≃ₐ[ℚ] L
  frob : ∀ a : 𝓞 L, p.1.ι (aux_sym_2504 • a) = p.1.ι a ^ (p.1.P : ℕ)
  g : aux_sym_6503
  aux_sym_7415 : w.AuxNs3444 aux_sym_2847 sc g
  fld_2971 : g.β * sc.T ≤ B
  aux_sym_8480 : (g.K : ℝ) ≤ Z
  aux_sym_4968 : Real.exp (g.K * g.η) ≤ Z
  N₁ : ℕ
  m₁ : ℕ
  aux_sym_7328 : ℕ
  fld_1473 : 2 ≤ N₁
  fld_423 : 1 ≤ m₁
  fld_2823 : m₁ ≤ aux_sym_7328
  fld_1624 : (N₁ : ℝ) * g.η ≤ 1 / 50
  aux_sym_5647 : (N₁ : ℝ) * m₁ * g.η = Real.log (p.1.P : ℕ)
  aux_sym_8422 : g.K = N₁ * aux_sym_7328
  υ : ℕ
  fld_1571 : sc.lo ^ 2 ≤ ((p.1.P : ℕ) : ℝ) ^ υ
  fld_189 : ((p.1.P : ℕ) : ℝ) ^ υ ≤ (p.1.P : ℕ) * sc.lo ^ 2
  γ : ℝ
  fld_329 : 0 < γ
  indep : Indep S (auxDef_2511 ℛ g) (g.β * Z).toNNReal sc.T γ

def AuxNs1355.logSqrtDef_10 {w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L} {sc : AuxStruct286} {B : ℝ} {aux_sym_2847 : ℕ} {ℛ : AuxNs205 w sc aux_sym_2847 B} {Z : ℝ}
    (aux_sym_5516 : 100 ≤ Z) (aux_sym_5715 : w.aux_sym_9065 ^ 10 ≤ Z) (aux_sym_10437 : Z ≤ sc.n) (aux_sym_8071 : Real.log sc.lo ≤ Real.sqrt Z)
    (aux_sym_433 : Real.log sc.Y ≤ Real.sqrt Z) {cp : FinsetStruct w.toExt} {p : aux_sym_360 L} {S : AuxNs2966 w.toAuxStruct6 cp p}
    (E : AuxNs1355 w sc B aux_sym_2847 ℛ Z cp p S) : AuxNs3964 L where
  w := w
  sc := sc
  B := B
  aux_sym_2847 := aux_sym_2847
  ℛ := ℛ
  Z := Z
  aux_sym_5516 := aux_sym_5516
  aux_sym_5715 := aux_sym_5715
  aux_sym_10437 := aux_sym_10437
  aux_sym_8071 := aux_sym_8071
  aux_sym_433 := aux_sym_433
  p := p
  aux_sym_10850 := E.aux_sym_10850
  pow_le := E.pow_le
  aux_sym_2504 := E.aux_sym_2504
  frob := E.frob
  g := E.g
  aux_sym_7415 := E.aux_sym_7415
  fld_2971 := E.fld_2971
  aux_sym_8480 := E.aux_sym_8480
  aux_sym_4968 := E.aux_sym_4968
  N₁ := E.N₁
  m₁ := E.m₁
  aux_sym_7328 := E.aux_sym_7328
  fld_1473 := E.fld_1473
  fld_423 := E.fld_423
  fld_2823 := E.fld_2823
  fld_1624 := E.fld_1624
  aux_sym_5647 := E.aux_sym_5647
  aux_sym_8422 := E.aux_sym_8422
  υ := E.υ
  fld_1571 := E.fld_1571
  fld_189 := E.fld_189
  cp := cp
  S := S
  γ := E.γ
  fld_329 := E.fld_329
  indep := E.indep


structure AuxNs3715 {β₀ A a : ℝ} {c : ℕ} {B : ℝ} (AuxStruct101 : aux_sym_2318 L β₀ A a c B) (K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105 : ℕ) where
  I_pos : 1 ≤ AuxStruct101.I
  aux_sym_10029 : 12 ≤ A
  fld_404 : 0 ≤ a
  fld_707 : 0 < β₀
  fld_10 : β₀ ≤ 1 / 10
  fld_1327 : Q ≤ K₀
  aux_sym_2048 : |NumberField.discr L| ≤ K₀
  number_field_fld_3 : ¬ (Q : ℤ) ∣ NumberField.discr L
  aux_sym_1041 : algHomExpNnrealDef_2 L AuxStruct101.w 20 cH
  fld_471 : 1 ≤ cH
  fld_2797 : cH ≤ c
  fld_2604 : (AuxStruct101.x ^ (a + 12)) ^ (cH + 1) ≤ AuxStruct101.sc.T
  prime_fld : Q.Prime
  fld_645 : 5 ≤ Q
  M₀ : ℕ
  fld_972 : 0 < M₀
  fld_2216 : AuxStruct101.η * AuxStruct101.x ^ (-7 : ℝ) ≤ AuxStruct101.η / M₀
  fld_60 : AuxStruct101.η / M₀ ≤ AuxStruct101.η * AuxStruct101.x ^ (-6 : ℝ)
  q₀ : ℕ
  prime_fld_3 : q₀.Prime
  fld_364 : idealAlgHomPrimeDef L 1 q₀ = 1
  fld_986 : AuxStruct101.x ^ ((a + 12) * cH + 10 * (a + 8)) ≤ q₀
  fld_2985 : (q₀ : ℝ) ≤ 2 * AuxStruct101.x ^ ((a + 12) * cH + 10 * (a + 8))
  Z : ℝ
  alg_hom_card_fld : (q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * AuxStruct101.x ^ (4 * (a + 30)) ≤ Z
  aux_sym_3820 : Z ≤ AuxStruct101.x ^ (40 * Fintype.card (L ≃ₐ[ℚ] L) * ((a + 12) * cH + 11 * (a + 31)))
  aux_sym_5516 : 100 ≤ Z
  sc' : AuxStruct286
  B' : ℝ
  aux_sym_2847 : ℕ
  ℛ : AuxNs205 AuxStruct101.w sc' aux_sym_2847 B'
  fld_380 : sc'.T = Z ^ aux_sym_10075
  n'_eq : sc'.n = ⌈Z⌉₊
  fld_1394 : sc'.ω = AuxStruct101.sc.ω
  fld_2492 : sc'.lo = AuxStruct101.sc.lo
  Y'_eq : sc'.Y = AuxStruct101.sc.Y
  aux_sym_5715 : AuxStruct101.w.aux_sym_9065 ^ 10 ≤ Z
  aux_sym_10437 : Z ≤ sc'.n
  aux_sym_8071 : Real.log sc'.lo ≤ Real.sqrt Z
  aux_sym_433 : Real.log sc'.Y ≤ Real.sqrt Z
  fld_321 : K₀ < q₀
  fld_2191 : Z ^ (10 * (aux_sym_10075 + aux_sym_1105) + 100) ≤ AuxStruct101.h
  aux_sym_10604 : sc'.T ^ 20 ≤ AuxStruct101.sc.T
  fld_1098 : 4 ≤ aux_sym_2847
  e'_eq : sc'.e = (sc'.T ^ aux_sym_2847)⁻¹
  aux_sym_2272 : AuxStruct101.sc.e ≤ sc'.e / sc'.T ^ 2
  fld_1227 : aux_sym_6503
  fld_1757 : ℕ
  fld_1830 : fld_1227.η = AuxStruct101.η / M₀
  exp_fld_3 : fld_1227.β = AuxStruct101.h * Real.exp (-(fld_1757 * (AuxStruct101.η / M₀)))
  exp_fld_8 : AuxStruct101.h * AuxStruct101.x / (Real.exp 1 * (q₀ : ℝ) ^ 2) ≤ fld_1227.β
  fld_1137 : fld_1227.β ≤ AuxStruct101.h * AuxStruct101.x / (q₀ : ℝ) ^ 2
  fld_2320 : AuxStruct101.w.AuxNs3444 aux_sym_2847 sc' fld_1227
  fld_498 : fld_1227.β * sc'.T ≤ B'
  fld_180 : fld_1227.K = fld_1757 + M₀ * AuxStruct101.K
  cp : FinsetStruct AuxStruct101.w.toExt
  fld_382 : ∀ p : aux_sym_360 L, AuxNs2966 AuxStruct101.w.toAuxStruct6 cp p
  supp : Finset (aux_sym_360 L)
  mem_supp : ∀ p : aux_sym_360 L, p ∈ supp ↔ (K₀ < (p.1.P : ℕ) ∧ (p.1.P : ℕ) ≤ q₀ ^ 2) ∨ (p.1.P : ℕ) = Q
  β : ℝ
  β_eq : β = AuxStruct101.h * AuxStruct101.x / (q₀ : ℝ) ^ 3
  γ : ℝ
  pl : ∀ p ∈ supp, AuxNs1355 AuxStruct101.w sc' B' aux_sym_2847 ℛ Z cp p (fld_382 p)
  fld_551 : ∀ p hp, (pl p hp).g.β = β
  fld_542 : ∀ p hp, (pl p hp).γ = γ
  fld_2924 : ∀ p hp, (pl p hp).N₁ = ⌈AuxStruct101.x ^ (2 * (a + 30))⌉₊
  log_fld_3 : ∀ p hp, (pl p hp).m₁ = ⌈Real.log (p.1.P : ℕ) * AuxStruct101.x ^ (a + 30)⌉₊
  exp_fld : ∀ p hp, AuxStruct101.h * AuxStruct101.x ≤ β * Real.exp ((((pl p hp).aux_sym_7328 : ℝ) - (pl p hp).m₁) * (pl p hp).N₁ * (pl p hp).g.η)
  exp_fld_5 : ∀ p hp, β * Real.exp ((((pl p hp).aux_sym_7328 : ℝ) - 1 - (pl p hp).m₁) * (pl p hp).N₁ * (pl p hp).g.η) <
    AuxStruct101.h * AuxStruct101.x
  fld_1504 : ∀ p hp, (AuxNs1355.logSqrtDef_10 aux_sym_5516 aux_sym_5715 aux_sym_10437 aux_sym_8071 aux_sym_433 (pl p hp)).AuxNs149 h_step_22687
  aux_sym_1081 : aux_sym_153 fld_382 supp ≤ Real.exp (Z ^ aux_sym_1105)
  r' : ℕ
  fld_1505 : (Q : ℝ) ^ r' * (q₀ : ℝ) ^ AuxStruct101.sc.n * AuxStruct101.sc.lo ^ 3 ≤ AuxStruct101.q
  fld_747 : AuxStruct101.q < (Q : ℝ) ^ (r' + 1) * (q₀ : ℝ) ^ AuxStruct101.sc.n * AuxStruct101.sc.lo ^ 3

namespace AuxNs3715

variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {AuxStruct101 : aux_sym_2318 L β₀ A a c B} {K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105 : ℕ}
  (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105)

def aux_decl_367 (p : aux_sym_360 L) (hp : p ∈ R.supp) : AuxNs3964 L :=
  AuxNs1355.logSqrtDef_10 R.aux_sym_5516 R.aux_sym_5715 R.aux_sym_10437 R.aux_sym_8071 R.aux_sym_433 (R.pl p hp)

def aux_sym_3124 : ℝ := AuxStruct101.η / R.M₀

end AuxNs3715

end aux_sym_10207
