module
public import Proofs.WittVector.WittMvpolyPolyEq11
public import Proofs.WittVector.WittPolyPrimeIff

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs391.AuxNs2726
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs272
open aux_sym_5167.aux_sym_10678.Core (AuxNs400)
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

section Witt
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

theorem witt_lem_57 (j : ℕ) (z u : WittVector p R) :
    WittVector.verschiebung^[j] z * u =
      WittVector.verschiebung^[j] (z * WittVector.frobenius^[j] u) := by
  induction j generalizing z with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, ← WittVector.verschiebung_mul_frobenius,
      ← Function.iterate_succ_apply' WittVector.frobenius]
    exact (Function.iterate_succ_apply _ _ _).symm

theorem witt_coeff_eq_lem_28 [CharP R p] (u : WittVector p R) (j : ℕ) :
    (WittVector.frobenius^[j] u).coeff 0 = u.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

theorem aux_eq_zero_lem_552 [CharP R p] {e u : WittVector p R} (he : e * u = 0)
    (hu : IsUnit (u.coeff 0)) : e = 0 := by
  have key : ∀ j, ∀ i < j, e.coeff i = 0 := by
    intro j
    induction j with
    | zero => intro i hi; omega
    | succ j ih =>
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact ih i hi
      · have h1 : (e * u).coeff i = e.coeff i * u.coeff 0 ^ p ^ i := by
          rw [WittVector.eq_iterate_verschiebung ih, witt_lem_57]
          have h2 :=
            WittVector.iterate_verschiebung_coeff (e.shift i * WittVector.frobenius^[i] u) i 0
          rw [zero_add] at h2
          rw [h2, WittVector.mul_coeff_zero, witt_coeff_eq_lem_28, WittVector.shift_coeff,
            add_zero, ← WittVector.eq_iterate_verschiebung ih]
        rw [he, WittVector.zero_coeff] at h1
        exact ((hu.pow _).mul_left_eq_zero).mp h1.symm
  ext i
  rw [WittVector.zero_coeff]
  exact key (i + 1) i (Nat.lt_succ_self i)

theorem eq_of_witt_poly_lem [CharP R p] (g : Polynomial (WittVector p R)) {a b : WittVector p R}
    (ha : g.eval a = 0) (hb : g.eval b = 0) (h0 : a.coeff 0 = b.coeff 0)
    (hu : IsUnit (((Polynomial.derivative g).eval a).coeff 0)) : b = a := by
  obtain ⟨r, hr⟩ := Polynomial.binomExpansion g a (b - a)
  rw [add_sub_cancel, hb, ha] at hr
  have hz : (b - a).coeff 0 = 0 := by
    have := map_sub (WittVector.constantCoeff (p := p) (R := R)) b a
    simp only [WittVector.constantCoeff_apply] at this
    rw [this, h0, sub_self]
  have hm : (b - a) * ((Polynomial.derivative g).eval a + r * (b - a)) = 0 := by
    linear_combination -hr
  refine sub_eq_zero.mp (aux_eq_zero_lem_552 hm ?_)
  rw [WittVector.add_coeff_zero, WittVector.mul_coeff_zero, hz, mul_zero, add_zero]
  exact hu

theorem of_witt_coeff_lem_6 [CharP R p] {x : WittVector p R}
    (h : IsUnit (x.coeff 0)) : IsUnit x :=
  ⟨WittVector.mkUnit (a := h.unit) (A := x) rfl, rfl⟩

end Witt

section Universal
variable {p : ℕ} [Fact p.Prime] {γ Φ B : Type} {s : ℕ} (𝓜 : AuxNs400 γ s Φ B)
  (c : γ → WittVector p (aux_sym_7932 p))

abbrev AuxNs3636 (p s : ℕ) [Fact p.Prime] : Type := MvPolynomial (Fin s × ℕ) (aux_sym_7932 p)

def coeffDef_18 : γ → AuxNs3636 p s := fun g => C ((c g).coeff 0)

def primeDef_107 (p s : ℕ) [Fact p.Prime] : Fin s → AuxNs3636 p s := fun i => X (i, 0)

def auxDef_7118 : AuxNs3636 p s := aux_sym_636 (coeffDef_18 (s := s) c) (primeDef_107 p s) 𝓜.dl

abbrev localizationDef_4 : Type := Localization.Away (auxDef_7118 𝓜 c)

def aux_sym_7275 : Polynomial (localizationDef_4 𝓜 c) :=
  𝓜.W.map ((algebraMap (AuxNs3636 p s) (localizationDef_4 𝓜 c)).comp (aux_sym_636 (coeffDef_18 c) (primeDef_107 p s)))

abbrev auxDef_642 : Type := AdjoinRoot (aux_sym_7275 𝓜 c)

def ringHomAlgHomDef_47 : AuxNs3636 p s →+* auxDef_642 𝓜 c :=
  (AdjoinRoot.of (aux_sym_7275 𝓜 c)).comp (algebraMap (AuxNs3636 p s) (localizationDef_4 𝓜 c))

def wittDef_6 : γ → WittVector p (auxDef_642 𝓜 c) :=
  fun g => WittVector.map (algebraMap (aux_sym_7932 p) (auxDef_642 𝓜 c)) (c g)

def wittDef_16 : Fin s → WittVector p (auxDef_642 𝓜 c) :=
  fun i => WittVector.mk p fun j => ringHomAlgHomDef_47 𝓜 c (X (i, j))

theorem alg_hom_eq_lem_351 (k : aux_sym_7932 p) : ringHomAlgHomDef_47 𝓜 c (C k) = algebraMap (aux_sym_7932 p) (auxDef_642 𝓜 c) k := rfl

theorem alg_hom_eval_of_ring_hom_lem {S : Type} [CommRing S] (μ : localizationDef_4 𝓜 c →+* S) (x : S) :
    (aux_sym_7275 𝓜 c).eval₂ μ x =
      mvpolyPolyEvalDef_14 ((μ.comp (algebraMap (AuxNs3636 p s) (localizationDef_4 𝓜 c))) ∘ coeffDef_18 c)
        ((μ.comp (algebraMap (AuxNs3636 p s) (localizationDef_4 𝓜 c))) ∘ primeDef_107 p s) x 𝓜.W := by
  unfold aux_sym_7275 mvpolyPolyEvalDef_14
  rw [Polynomial.eval₂_map, ← RingHom.comp_assoc, eq_of_ring_hom_lem_290]

theorem aux_eq_zero_lem_378 :
    mvpolyPolyEvalDef_14 (ringHomAlgHomDef_47 𝓜 c ∘ coeffDef_18 c) (ringHomAlgHomDef_47 𝓜 c ∘ primeDef_107 p s)
      (AdjoinRoot.root (aux_sym_7275 𝓜 c)) 𝓜.W = 0 := by
  have := alg_hom_eval_of_ring_hom_lem 𝓜 c (AdjoinRoot.of (aux_sym_7275 𝓜 c))
    (AdjoinRoot.root (aux_sym_7275 𝓜 c))
  rw [AdjoinRoot.eval₂_root] at this
  exact this.symm

theorem aux_lem_10903 : IsUnit (ringHomAlgHomDef_47 𝓜 c (auxDef_7118 𝓜 c)) :=
  (IsLocalization.Away.algebraMap_isUnit (auxDef_7118 𝓜 c)).map (AdjoinRoot.of _)

theorem of_mvpoly_ideal_lem_18 {I : Ideal (MvPolynomial γ ℤ)} (hc : AuxNs1139 I c) :
    AuxNs1139 I (ringHomAlgHomDef_47 𝓜 c ∘ coeffDef_18 c) :=
  of_mvpoly_ideal_lem_41 ((ringHomAlgHomDef_47 𝓜 c).comp (C.comp WittVector.constantCoeff)) hc

theorem poly_of_mvpoly_ideal_lem {I : Ideal (MvPolynomial γ ℤ)} (hM : mvpolyPolyIdealDef_4 𝓜 I)
    (hc : AuxNs1139 I c) :
    IsUnit (mvpolyPolyEvalDef_14 (ringHomAlgHomDef_47 𝓜 c ∘ coeffDef_18 c) (ringHomAlgHomDef_47 𝓜 c ∘ primeDef_107 p s)
      (AdjoinRoot.root (aux_sym_7275 𝓜 c)) (Polynomial.derivative 𝓜.W)) := by
  have hd : IsUnit (aux_sym_636 (ringHomAlgHomDef_47 𝓜 c ∘ coeffDef_18 c) (ringHomAlgHomDef_47 𝓜 c ∘ primeDef_107 p s) 𝓜.dl) := by
    rw [← of_mvpoly_lem_168]; exact aux_lem_10903 𝓜 c
  exact (hM _ _ _ _ (fun f => ↑hd.unit⁻¹ * mvpolyPolyEvalDef_14 (ringHomAlgHomDef_47 𝓜 c ∘ coeffDef_18 c)
    (ringHomAlgHomDef_47 𝓜 c ∘ primeDef_107 p s) (AdjoinRoot.root _) (𝓜.el f)) (of_mvpoly_ideal_lem_18 𝓜 c hc) hd
    (aux_eq_zero_lem_378 𝓜 c) (fun f => by rw [← mul_assoc, IsUnit.mul_val_inv, one_mul])).1

theorem of_ring_hom_lem_198 {A : Type} [CommRing A] [Nontrivial A] (f : aux_sym_7932 p →+* A) :
    CharP A p :=
  charP_of_injective_ringHom f.injective p

theorem witt_eq_lem_5 :
    WittVector.constantCoeff ∘ wittDef_6 𝓜 c = ringHomAlgHomDef_47 𝓜 c ∘ coeffDef_18 c := by
  funext g; simp [wittDef_6, coeffDef_18, WittVector.map_coeff, alg_hom_eq_lem_351]

theorem witt_eq_lem_31 :
    WittVector.constantCoeff ∘ wittDef_16 𝓜 c = ringHomAlgHomDef_47 𝓜 c ∘ primeDef_107 p s := by
  funext i; simp [wittDef_16, primeDef_107]

theorem witt_coeff_eq_of_mvpoly_lem_3 {I : Ideal (MvPolynomial γ ℤ)} (hM : mvpolyPolyIdealDef_4 𝓜 I)
    (hc : AuxNs1139 I c) [Nontrivial (auxDef_642 𝓜 c)] :
    ∃ (Θ : WittVector p (auxDef_642 𝓜 c)) (v : Φ → WittVector p (auxDef_642 𝓜 c)),
      Θ.coeff 0 = AdjoinRoot.root (aux_sym_7275 𝓜 c) ∧
      aux_decl_954 𝓜 (wittDef_6 𝓜 c) (wittDef_16 𝓜 c) Θ v := by
  have : CharP (auxDef_642 𝓜 c) p := of_ring_hom_lem_198 ((ringHomAlgHomDef_47 𝓜 c).comp C)
  have aux_sym_5102 : ∀ (a : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (θ : WittVector p (auxDef_642 𝓜 c)),
      (mvpolyPolyEvalDef_14 (wittDef_6 𝓜 c) (wittDef_16 𝓜 c) θ a).coeff 0 =
        mvpolyPolyEvalDef_14 (ringHomAlgHomDef_47 𝓜 c ∘ coeffDef_18 c) (ringHomAlgHomDef_47 𝓜 c ∘ primeDef_107 p s) (θ.coeff 0) a := by
    intro a θ
    have := eq_of_mvpoly_poly_lem_26 WittVector.constantCoeff (wittDef_6 𝓜 c) (wittDef_16 𝓜 c) θ a
    rw [witt_eq_lem_5, witt_eq_lem_31] at this
    exact this
  have hat : ∀ f : MvPolynomial (γ ⊕ Fin s) ℤ,
      (aux_sym_636 (wittDef_6 𝓜 c) (wittDef_16 𝓜 c) f).coeff 0 =
        aux_sym_636 (ringHomAlgHomDef_47 𝓜 c ∘ coeffDef_18 c) (ringHomAlgHomDef_47 𝓜 c ∘ primeDef_107 p s) f := by
    intro f
    have := of_mvpoly_lem_168 WittVector.constantCoeff (wittDef_6 𝓜 c) (wittDef_16 𝓜 c) f
    rw [witt_eq_lem_5, witt_eq_lem_31] at this
    exact this
  obtain ⟨Θ, hΘ, h_step_23845⟩ := AuxNs272.AuxNs4139.aux_sym_4325 p (auxDef_642 𝓜 c) 1
    (𝓜.W.map (aux_sym_636 (wittDef_6 𝓜 c) (wittDef_16 𝓜 c)))
    (WittVector.teichmuller p (AdjoinRoot.root (aux_sym_7275 𝓜 c))) one_pos
    (by
      intro j hj
      obtain rfl : j = 0 := by omega
      rw [Polynomial.eval_map, WittVector.zero_coeff]
      have h := aux_sym_5102 𝓜.W (WittVector.teichmuller p (AdjoinRoot.root (aux_sym_7275 𝓜 c)))
      rw [WittVector.teichmuller_coeff_zero, aux_eq_zero_lem_378] at h
      exact h)
    (by
      rw [Polynomial.derivative_map, Polynomial.eval_map]
      have h := aux_sym_5102 (Polynomial.derivative 𝓜.W)
        (WittVector.teichmuller p (AdjoinRoot.root (aux_sym_7275 𝓜 c)))
      rw [WittVector.teichmuller_coeff_zero] at h
      exact (congrArg IsUnit h).mpr (poly_of_mvpoly_ideal_lem 𝓜 c hM hc))
  have hdl : IsUnit (aux_sym_636 (wittDef_6 𝓜 c) (wittDef_16 𝓜 c) 𝓜.dl) := by
    apply of_witt_coeff_lem_6
    rw [hat, ← of_mvpoly_lem_168]
    exact aux_lem_10903 𝓜 c
  refine ⟨Θ, fun f => ↑hdl.unit⁻¹ * mvpolyPolyEvalDef_14 (wittDef_6 𝓜 c) (wittDef_16 𝓜 c) Θ (𝓜.el f),
    (h_step_23845 0 one_pos).trans (WittVector.teichmuller_coeff_zero _ _), hdl, ?_, fun f => ?_⟩
  · rw [Polynomial.eval_map] at hΘ; exact hΘ
  · rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]

theorem aux_lem_29186 {S : Type} [CommRing S] [Algebra (aux_sym_7932 p) S] {T : Fin s → WittVector p S}
    {Θ : WittVector p S} {v : Φ → WittVector p S}
    (aux_sym_2202 : aux_decl_954 𝓜 (fun g => WittVector.map (algebraMap (aux_sym_7932 p) S) (c g)) T Θ v) :
    ∃ φ : auxDef_642 𝓜 c →+* S,
      (∀ q, φ (ringHomAlgHomDef_47 𝓜 c q) = eval₂ (algebraMap (aux_sym_7932 p) S) (fun aux_sym_9412 => (T aux_sym_9412.1).coeff aux_sym_9412.2) q) ∧
        φ (AdjoinRoot.root (aux_sym_7275 𝓜 c)) = Θ.coeff 0 := by
  set cS : γ → WittVector p S := fun g => WittVector.map (algebraMap (aux_sym_7932 p) S) (c g)
  let β₀ : AuxNs3636 p s →+* S := eval₂Hom (algebraMap (aux_sym_7932 p) S) fun aux_sym_9412 => (T aux_sym_9412.1).coeff aux_sym_9412.2
  have h_step_42089 : β₀ ∘ coeffDef_18 c = WittVector.constantCoeff ∘ cS := by
    funext g; simp [β₀, coeffDef_18, cS, WittVector.map_coeff]
  have h_step_54648 : β₀ ∘ primeDef_107 p s = WittVector.constantCoeff ∘ T := by
    funext i; simp [β₀, primeDef_107]
  have h_step_38061 : IsUnit (β₀ (auxDef_7118 𝓜 c)) := by
    rw [auxDef_7118, of_mvpoly_lem_168, h_step_42089, h_step_54648, ← of_mvpoly_lem_168]
    exact aux_sym_2202.1.map _
  let μ : localizationDef_4 𝓜 c →+* S := IsLocalization.Away.lift (auxDef_7118 𝓜 c) h_step_38061
  have hμ : μ.comp (algebraMap (AuxNs3636 p s) (localizationDef_4 𝓜 c)) = β₀ :=
    IsLocalization.Away.lift_comp _ h_step_38061
  have aux_sym_5102 : (aux_sym_7275 𝓜 c).eval₂ μ (Θ.coeff 0) = 0 := by
    rw [alg_hom_eval_of_ring_hom_lem, hμ, h_step_42089, h_step_54648]
    have := eq_of_mvpoly_poly_lem_26 WittVector.constantCoeff cS T Θ 𝓜.W
    rw [aux_sym_2202.2.1, map_zero] at this
    exact this.symm
  refine ⟨AdjoinRoot.lift μ (Θ.coeff 0) aux_sym_5102, fun q => ?_, AdjoinRoot.lift_root aux_sym_5102⟩
  simp only [ringHomAlgHomDef_47, RingHom.comp_apply, AdjoinRoot.lift_of]
  exact RingHom.congr_fun hμ q

end Universal

theorem aux_lem_7174 {p : ℕ} [Fact p.Prime] {ι S S' : Type} [CommRing S] [Algebra (aux_sym_7932 p) S] [CommRing S']
    [Algebra (aux_sym_7932 p) S'] {dep : ι → ℕ} (φ : S →+* S')
    (hf : ∀ k, φ (algebraMap (aux_sym_7932 p) S k) = algebraMap (aux_sym_7932 p) S' k) (z : aux_sym_3628 p ι S) (Q : AuxStruct4 (aux_sym_7932 p) dep) :
    ev (aux_sym_7932 p) dep (fun l => WittVector.map φ (z l)) Q = φ (ev (aux_sym_7932 p) dep z Q) := by
  simp only [ev, MvPolynomial.aeval_def, WittVector.map_coeff]
  rw [MvPolynomial.hom_eval₂]
  congr 1
  ext k
  exact (hf k).symm

end aux_sym_5167.V.AuxNs391.AuxNs2726
