import Proofs.PolynomialRings.EffectiveFormFinrankLePred56
set_option autoImplicit false

noncomputable section
open PolynomialRingsNs1080.MatrixLinearNs1998
namespace SmoothHypersurfaces.EffectiveForm
namespace ConvexMeasureNs988
def polynomialRingsDef_766 (n d N : ℕ) (t : ℕ → ℂ) (i : MatrixLinearNs1568 n d N) : ℂ := t (InjTypeclass.cd i)
def Q (E : ℕ → ℕ) (n d N : ℕ) (t : ℕ → ℂ) (b : ℕ) : Prop := 3 ≤ d → ArtinGaloisNs1422 (polynomialRingsDef_766 n d N t) → IsMatrixCoeffMvpolyExistsPred (E b) b (mvpolyPolySumDef_66 (polynomialRingsDef_766 n d N t)) (polynomialRingsDef_766 n d N t)
theorem core_arithmetic_le_lem_4224 {Γ : CoreArithmeticNs2664} {k : Γ.α → ℕ} {g : ℕ → ℕ} (hg : Primrec g) (h : PolynomialRingsNs1072 Γ k) : PolynomialRingsNs1072 Γ fun a => g (k a) := h.elim fun f h => ⟨fun e => g (f e), hg.comp h.1, fun a => congrArg g (h.2 a)⟩
theorem pm {a b a' b' : ℕ} (h : a ≤ a') (k : b ≤ b') : a.pair b ≤ a'.pair b' :=
  (h.eq_or_lt.elim (fun e => (congrArg (Nat.pair · b) e).le) fun l => (Nat.pair_lt_pair_left b l).le).trans (k.eq_or_lt.elim (fun e => (congrArg a'.pair e).le) fun l => (Nat.pair_lt_pair_right a' l).le)
theorem polynomial_rings_eq_lem_4466 (K : ArtinGaloisNs206) (m : IsFinrankLePred56) (sum_exists_of_lin_indep_lem : IsPolynomialRingsEqPred1492) (artin_galois_prop_of_ideal_lem_22 : IsMvpolyPolyEqPred90) {E : ℕ → ℕ} (hE : Primrec E) (Γ : CoreArithmeticNs2664) {n d N b : Γ.α → ℕ} (hn : PolynomialRingsNs1072 Γ n) (hd : PolynomialRingsNs1072 Γ d) (hN : PolynomialRingsNs1072 Γ N) (hb : PolynomialRingsNs1072 Γ b) :
    PolynomialRingsNs1076 Γ fun a => Q E (n a) (d a) (N a) (Γ.arr a) (b a) := by
  have i := (K.mor Γ fun a => MatrixLinearNs1568 (n a) (d a) (N a)).2.2.2.1
  have v := K.core_arithmetic_eq_lem_20320.2.2.1 (Γ.primeDef_258 fun a => MatrixLinearNs1568 (n a) (d a) (N a)) (fun z => InjTypeclass.cd z.2) i
  obtain ⟨t, p, u⟩ := sum_exists_of_lin_indep_lem Γ n d N (fun a => polynomialRingsDef_766 (n a) (d a) (N a) (Γ.arr a)) hn hd hN v
  have f := artin_galois_prop_of_ideal_lem_22 Γ (fun a => MatrixLinearNs1568 (n a) (d a) (N a)) t (fun a => E (b a)) b n (fun a => polynomialRingsDef_766 (n a) (d a) (N a) (Γ.arr a)) _ (core_arithmetic_le_lem_4224 hE hb) hb hn v p
  have l := K.core_arithmetic_eq_lem_18562.2.1 Γ _ ((K.num.1 Γ (fun _ => 3) d (core_arithmetic_le_lem_4224 (Primrec.const 3) hd) hd).2.2.2 _ Primrec.nat_le)
  exact (m.1 Γ _ _ l (m.1 Γ _ _ u f).2).2
end ConvexMeasureNs988
open ConvexMeasureNs988 in
theorem convex_measure_eq_lem_3738 : IsPolynomialRingsEqPred1598 → ArtinGaloisNs206 → IsComputableMonoExistsPred4 → IsFinrankLePred56 → IsPolynomialRingsEqPred1492 → IsMvpolyPolyEqPred90 → CompleteVarieties → ArtinGaloisNs50 := by
  rintro ⟨L⟩ K s m sum_exists_of_lin_indep_lem artin_galois_prop_of_ideal_lem_22 co E hE
  have u1 : Primrec fun e : ℕ => e.unpair.1 := Primrec.fst.comp Primrec.unpair
  have core_arithmetic_eq_lem_20322 : Primrec fun e : ℕ => e.unpair.2 := Primrec.snd.comp Primrec.unpair
  have k : PolynomialRingsNs1072 (((top L).primeDef_258 fun _ => ℕ).primeDef_258 fun _ => ℕ) fun w => w.1.1.1 := ⟨fun e => e.unpair.1.unpair.1, u1.comp u1, fun w => by simp only [Nat.unpair_pair]; rfl⟩
  have f := polynomial_rings_eq_lem_4466 K m sum_exists_of_lin_indep_lem artin_galois_prop_of_ideal_lem_22 hE _ (core_arithmetic_le_lem_4224 u1 k) (core_arithmetic_le_lem_4224 u1 (core_arithmetic_le_lem_4224 core_arithmetic_eq_lem_20322 k)) (core_arithmetic_le_lem_4224 core_arithmetic_eq_lem_20322 (core_arithmetic_le_lem_4224 core_arithmetic_eq_lem_20322 k)) (K.mor ((top L).primeDef_258 fun _ => ℕ) fun _ => ℕ).2.2.2.1
  have g := (K.bdd ((top L).primeDef_258 fun _ => ℕ) (fun _ => Unit) (K.core_arithmetic_eq_lem_18274 _ (fun _ => Unit) (fun _ => Unit) 0).1 (fun z => z.2) (K.mor (top L) fun _ => ℕ).2.2.2.1).1
    (fun z b => Q E z.1.1.unpair.1 z.1.1.unpair.2.unpair.1 z.1.1.unpair.2.unpair.2 z.1.2 b) f
  obtain ⟨G, c, h⟩ := s L (fun a M => ∃ b ≤ M, Q E a.1.unpair.1 a.1.unpair.2.unpair.1 a.1.unpair.2.unpair.2 a.2 b) (fun k => k.pair (k.pair k))
    (Primrec₂.natPair.comp Primrec.id (Primrec₂.natPair.comp Primrec.id Primrec.id)) g fun a => ⟨fun _ _ l ⟨b, x, y⟩ => ⟨b, x.trans l, y⟩, by
      by_contra z
      exact z ⟨0, 0, le_rfl, fun d3 nu => (z ((co _ _ _ _ d3 nu).exists.imp fun b q => ⟨b, le_rfl, fun _ _ => q _⟩)).elim⟩⟩
  refine ⟨G, c, fun σ n l1 d sqrtNormIntegralDef N core_arithmetic_le_lem_1308 y d3 nu => ?_⟩
  obtain ⟨b, l, q⟩ := h σ (n.pair (d.pair N), Function.extend InjTypeclass.cd y 0) (pm l1 (pm sqrtNormIntegralDef core_arithmetic_le_lem_1308))
  simp only [Nat.unpair_pair] at q
  rw [Q, show polynomialRingsDef_766 n d N (Function.extend InjTypeclass.cd y 0) = y from funext fun i => InjTypeclass.inj.extend_apply y 0 i] at q
  exact ⟨b, l, q d3 nu⟩
end SmoothHypersurfaces.EffectiveForm
