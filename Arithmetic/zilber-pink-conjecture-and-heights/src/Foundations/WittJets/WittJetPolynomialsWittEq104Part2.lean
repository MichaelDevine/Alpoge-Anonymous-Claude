module
public import Foundations.WittJets.WittJetPolynomialsIdealEq354Part2
public import Foundations.TensorSpectrum.WittJetPolynomialsMainArtinGaloisMemPart2
public import Foundations.WittJets.WittJetPolynomialsCoeffEq724Part2

@[expose] public section

noncomputable section
namespace WittJetPolynomials
open MvPolynomial
open scoped Polynomial ENNReal

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k]

namespace WittSubspaceNs810

theorem witt_eq_lem_104 {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] (f : B →+* C) (g : A →+* B)
    (x : WittVector p A) : WittVector.map f (WittVector.map g x) = WittVector.map (f.comp g) x := by
  ext j; simp [WittVector.map_coeff]
theorem witt_eq_lem_108 {A : Type*} [CommRing A] (f : A →+* A) (hf : ∀ x, f x = x) (x : WittVector p A) :
    WittVector.map f x = x := by
  ext j; simp [WittVector.map_coeff, hf]
theorem mvpoly_poly_coeff_eq_lem_138 (i : Fin n) (P : MvPolynomial (V n) k) : (shift p k i P).coeff 0 = P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    show ((shift p k i) (algebraMap k _ c)).coeff 0 = algebraMap k _ c
    rw [AlgHom.commutes, Polynomial.algebraMap_apply, Polynomial.coeff_C_zero]
  | add P Q hP hQ => rw [map_add, Polynomial.coeff_add, hP, hQ]
  | mul_X P v hP =>
    rw [map_mul, Polynomial.mul_coeff_zero, hP]
    congr 1
    rw [show shift p k i (X v) = _ from ideal_eq_lem_354 _ v]
    split_ifs
    · rw [Polynomial.coeff_zero_eq_eval_zero, WittSubspaceNs756.witt_teichmuller_poly_eq_lem]; simp [threeSiteGhzOrWittVar]
    · simp [threeSiteGhzOrWittVar, WittVector.map_coeff]
end WittSubspaceNs810

theorem witt_subspace_eq_of_witt_mvpoly_lem_34 (z : Fin n → WittVector p k) (P : MvPolynomial (V n) k) :
    constantCoeff (trans z P) = ev k z P := by
  have hu : ∀ i, WittVector.map (constantCoeff : MvPolynomial (V n) k →+* k)
      (threeSiteGhzOrWittVar p k i) = 0 := by
    intro i; ext j; simp [threeSiteGhzOrWittVar, WittVector.map_coeff]
  have hc : ∀ i, WittVector.map (constantCoeff : MvPolynomial (V n) k →+* k)
      (IsAbelianHeightsLePred24 p k (MvPolynomial (V n) k) (z i)) = z i := by
    intro i
    rw [WittJetPolynomials.IsAbelianHeightsLePred24, WittSubspaceNs810.witt_eq_lem_104]
    exact WittSubspaceNs810.witt_eq_lem_108 _ (fun x => by simp) _
  have key : (constantCoeff : MvPolynomial (V n) k →+* k).comp
      (trans z : MvPolynomial (V n) k →+* MvPolynomial (V n) k) =
      (ev k z : MvPolynomial (V n) k →+* k) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      show constantCoeff (trans z (C c)) = ev k z (C c)
      simp [MvPolynomial.algHom_C]
    · intro v
      show constantCoeff (trans z (X v)) = ev k z (X v)
      simp only [WittJetPolynomials.trans, ideal_eq_lem_354]
      rw [← WittVector.map_coeff (constantCoeff : MvPolynomial (V n) k →+* k), map_add, hu, hc,
        add_zero]
  exact DFunLike.congr_fun key P
theorem poly_eq_of_witt_lem (z : Fin n → WittVector p k) : ConvexMeasureNs1104 (fun i => shift p k i) (trans z) := by
  intro i P a
  show trans z ((shift p k i P).coeff a) = (shift p k i (trans z P)).coeff a
  have matrix_linear_exists_lem_288 : ∀ i', WittVector.map
      ((Polynomial.mapAlgHom (trans z) :
          (MvPolynomial (V n) k)[X] →ₐ[k] (MvPolynomial (V n) k)[X]) :
        (MvPolynomial (V n) k)[X] →+* (MvPolynomial (V n) k)[X])
      (WittVector.map Polynomial.C (threeSiteGhzOrWittVar p k i') +
        if i' = i then WittVector.teichmuller p Polynomial.X else 0) =
      WittVector.map (shift p k i : MvPolynomial (V n) k →+* (MvPolynomial (V n) k)[X])
        (IsAbelianHeightsLePred24 p k _ (z i') + threeSiteGhzOrWittVar p k i') := by
    intro i'
    have h1 : ((Polynomial.mapAlgHom (trans z) : (MvPolynomial (V n) k)[X] →ₐ[k]
        (MvPolynomial (V n) k)[X]) : (MvPolynomial (V n) k)[X] →+* (MvPolynomial (V n) k)[X]).comp
        Polynomial.C =
        Polynomial.C.comp (trans z : MvPolynomial (V n) k →+* MvPolynomial (V n) k) :=
      RingHom.ext fun x => by simp [Polynomial.coe_mapAlgHom]
    have h2 : (Polynomial.C : MvPolynomial (V n) k →+* (MvPolynomial (V n) k)[X]).comp
        (algebraMap k (MvPolynomial (V n) k)) = algebraMap k (MvPolynomial (V n) k)[X] :=
      RingHom.ext fun c => (Polynomial.algebraMap_apply c).symm
    have hT : WittVector.map (trans z : MvPolynomial (V n) k →+* MvPolynomial (V n) k)
        (threeSiteGhzOrWittVar p k i') = IsAbelianHeightsLePred24 p k _ (z i') + threeSiteGhzOrWittVar p k i' := witt_mvpoly_poly_prop_lem_12 _ i'
    have hS : WittVector.map (shift p k i : MvPolynomial (V n) k →+* (MvPolynomial (V n) k)[X])
        (threeSiteGhzOrWittVar p k i') = WittVector.map Polynomial.C (threeSiteGhzOrWittVar p k i') +
          (if i' = i then WittVector.teichmuller p Polynomial.X else 0) := witt_mvpoly_poly_prop_lem_12 _ i'
    have hd : WittVector.map ((Polynomial.mapAlgHom (trans z) : (MvPolynomial (V n) k)[X] →ₐ[k]
        (MvPolynomial (V n) k)[X]) : (MvPolynomial (V n) k)[X] →+* (MvPolynomial (V n) k)[X])
        (if i' = i then WittVector.teichmuller p (Polynomial.X : (MvPolynomial (V n) k)[X])
          else 0) =
        if i' = i then WittVector.teichmuller p Polynomial.X else 0 := by
      split_ifs
      · rw [WittVector.map_teichmuller]; simp [Polynomial.coe_mapAlgHom]
      · exact map_zero _
    rw [map_add, map_add, witt_eq_lem_80, hS, hd, WittSubspaceNs810.witt_eq_lem_104, h1, ← WittSubspaceNs810.witt_eq_lem_104, hT, map_add,
      WittJetPolynomials.IsAbelianHeightsLePred24, WittJetPolynomials.IsAbelianHeightsLePred24, WittSubspaceNs810.witt_eq_lem_104, h2, add_assoc]
  have key : Polynomial.mapAlgHom (trans z) (shift p k i P) = shift p k i (trans z P) := by
    unfold WittJetPolynomials.shift WittJetPolynomials.trans
    rw [witt_eq_lem_238, witt_eq_lem_238]
    exact congrArg (fun Z => ev k Z P) (funext matrix_linear_exists_lem_288)
  rw [← key, Polynomial.coe_mapAlgHom, Polynomial.coeff_map]
  rfl
theorem witt_subspace_eq_of_witt_lem_70 (z : Fin n → WittVector p k) : CoreArithmeticNs1322 wittPrimeDef_6 (trans z) := by
  rintro ⟨i, j⟩
  have hc : ∀ l, (IsAbelianHeightsLePred24 p k (MvPolynomial (V n) k) (z i)).coeff l ∈
      supported k {u : V n | wittPrimeDef_6 u < wittPrimeDef_6 (i, j)} := by
    intro l; rw [WittJetPolynomials.IsAbelianHeightsLePred24, WittVector.map_coeff]; exact Subalgebra.algebraMap_mem _ _
  have hu : ∀ l < j, (threeSiteGhzOrWittVar p k i).coeff l ∈ supported k {u : V n | wittPrimeDef_6 u < wittPrimeDef_6 (i, j)} := by
    intro l hl
    simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk]
    apply X_mem_supported.2
    show wittPrimeDef_6 (i, l) < wittPrimeDef_6 (i, j)
    have := i.pos
    simp only [wittPrimeDef_6]; nlinarith
  have key := core_arithmetic_mem_lem_842 (supported k {u : V n | wittPrimeDef_6 u < wittPrimeDef_6 (i, j)}).toSubring j
    (fun l _ => hc l) hu
  have h := add_mem key (hc j)
  rw [sub_right_comm, sub_add_cancel] at h
  simpa [WittJetPolynomials.trans, ideal_eq_lem_354, threeSiteGhzOrWittVar] using h
namespace WittSubspaceNs810

theorem witt_teichmuller_poly_eq_lem_2 (i : Fin n) (v : V n) : shift p k i (X v) =
    (WittVector.map Polynomial.C (threeSiteGhzOrWittVar p k v.1) +
      if v.1 = i then WittVector.teichmuller p Polynomial.X else 0).coeff v.2 := by
  exact ideal_eq_lem_354 _ v
theorem witt_poly_coeff_eq_lem (i : Fin n) (j : ℕ) :
    (WittVector.map Polynomial.C (threeSiteGhzOrWittVar p k i)).coeff j = Polynomial.C (X (i, j)) := by
  simp [threeSiteGhzOrWittVar, WittVector.map_coeff]
theorem witt_teichmuller_mvpoly_mem_lem_2 (s : Set (V n)) (l a : ℕ) :
    ((WittVector.teichmuller p (Polynomial.X : (MvPolynomial (V n) k)[X])).coeff l).coeff a ∈
      supported k s := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rw [WittVector.teichmuller_coeff_zero, Polynomial.coeff_X]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  · rw [WittVector.teichmuller_coeff_pos _ _ _ hl]; simp
private theorem poly_supp_iff_of_mvpoly_lem {s : Set (V n)} {f : (MvPolynomial (V n) k)[X]} :
    f ∈ (Polynomial.mapRingHom (supported k s).toSubring.subtype).range ↔
      ∀ a, f.coeff a ∈ supported k s := by
  constructor
  · rintro ⟨g, rfl⟩ a
    rw [Polynomial.coe_mapRingHom, Polynomial.coeff_map]
    exact (g.coeff a).2
  · intro h
    obtain ⟨g, hg⟩ := (Polynomial.lifts_iff_coeff_lifts (f := (supported k s).toSubring.subtype)
      f).2 fun a => ⟨⟨_, h a⟩, rfl⟩
    exact ⟨g, hg⟩
theorem coreArithmeticDef_100 (i : Fin n) (v : V n) (a : ℕ) :
    (shift p k i (X v)).coeff a ∈ supported k {u | wittPrimeDef_6 u ≤ wittPrimeDef_6 v} := by
  have hx : ∀ l ≤ v.2, (WittVector.map Polynomial.C (threeSiteGhzOrWittVar p k v.1)).coeff l ∈
      (Polynomial.mapRingHom (supported k {u : V n | wittPrimeDef_6 u ≤ wittPrimeDef_6 v}).toSubring.subtype).range := by
    intro l hl
    rw [poly_supp_iff_of_mvpoly_lem, witt_poly_coeff_eq_lem]
    intro b
    rw [Polynomial.coeff_C]
    split_ifs
    · apply X_mem_supported.2
      show wittPrimeDef_6 (v.1, l) ≤ wittPrimeDef_6 v
      simp only [wittPrimeDef_6]; gcongr
    · exact zero_mem _
  have hy : ∀ l, (if v.1 = i then
      WittVector.teichmuller p (Polynomial.X : (MvPolynomial (V n) k)[X]) else 0).coeff l ∈
      (Polynomial.mapRingHom (supported k {u : V n | wittPrimeDef_6 u ≤ wittPrimeDef_6 v}).toSubring.subtype).range := by
    intro l; rw [poly_supp_iff_of_mvpoly_lem]; intro b
    split_ifs
    · exact witt_teichmuller_mvpoly_mem_lem_2 _ l b
    · simp
  have h := add_mem (core_arithmetic_mem_lem_842 _ v.2 (fun l hl => hx l hl.le) (fun l _ => hy l))
    (add_mem (hx v.2 le_rfl) (hy v.2))
  rw [sub_sub, sub_add_cancel] at h
  rw [witt_teichmuller_poly_eq_lem_2]
  exact poly_supp_iff_of_mvpoly_lem.1 h a
end WittSubspaceNs810

namespace WittSubspaceNs810

def mvpolyPolyDef_64 (σ : Type*) (w : σ → ℕ) : FilteredRingGrading (MvPolynomial σ k)[X] where
  F x := { carrier := {G | ∀ a, ∀ c ∈ (G.coeff a).support, ((Finsupp.weight w c + a : ℕ) : ℤ) = x}
           zero_mem' := fun a c hc => by simp at hc
           add_mem' := fun {G H} hG hH a c hc => by
             classical
             rw [Polynomial.coeff_add] at hc
             rcases Finset.mem_union.mp (support_add hc) with h | h
             exacts [hG a c h, hH a c h]
           neg_mem' := fun {G} hG a c hc => hG a c (by simpa using hc) }
  one := by
    intro a c hc
    rw [Polynomial.coeff_one] at hc
    split_ifs at hc with h
    · subst h; rw [← C_1] at hc; rw [PolynomialRingsNs590.mvpoly_poly_supp_eq_zero_lem_12 hc]; simp
    · simp at hc
  mul := by
    intro x y G H hG hH a c hc
    classical
    rw [Polynomial.coeff_mul] at hc
    obtain ⟨⟨b, d⟩, supp_coeff_le_of_mvpoly_poly_lem_80, hc'⟩ := Finset.mem_biUnion.mp (support_sum hc)
    obtain ⟨c1, h1, c2, h2, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hc')
    have hbd' : b + d = a := by simpa using supp_coeff_le_of_mvpoly_poly_lem_80
    have e1 := hG b c1 h1
    have e2 := hH d c2 h2
    rw [← e1, ← e2, map_add, ← hbd']; push_cast; ring

theorem supp_coeff_iff_of_mvpoly_poly_lem {σ : Type*} {w : σ → ℕ} {x : ℤ} {G : (MvPolynomial σ k)[X]} :
    G ∈ (mvpolyPolyDef_64 σ w).F x ↔ ∀ a, ∀ c ∈ (G.coeff a).support, ((Finsupp.weight w c + a : ℕ) : ℤ) = x :=
  Iff.rfl
theorem hom (i : Fin n) (v : V n) (a : ℕ) :
    ∀ c ∈ ((shift p k i (X v)).coeff a).support, Finsupp.weight (sumDef_514 p) c + a = sumDef_514 p v := by
  intro c hc
  have hW : LinearRecurrenceNs54 (mvpolyPolyDef_64 (k := k) (V n) (sumDef_514 p)) 1 v.2
      (WittVector.map Polynomial.C (threeSiteGhzOrWittVar p k v.1) +
        if v.1 = i then WittVector.teichmuller p (Polynomial.X : (MvPolynomial (V n) k)[X])
        else 0) := by
    refine LinearRecurrenceNs54.add ?_ ?_
    · intro j _
      rw [witt_poly_coeff_eq_lem, supp_coeff_iff_of_mvpoly_poly_lem]
      intro b c' hc'
      rw [Polynomial.coeff_C] at hc'
      split_ifs at hc' with hb
      · rw [PolynomialRingsNs590.polynomial_rings_eq_of_mvpoly_poly_lem_1124 hc', PolynomialRingsNs590.witt_subspace_eq_lem_186, hb]; simp [sumDef_514]
      · simp at hc'
    · split_ifs
      · refine LinearRecurrenceNs54.witt_teichmuller_prop_lem_4 ?_
        rw [supp_coeff_iff_of_mvpoly_poly_lem]; intro b c' hc'
        rw [Polynomial.coeff_X] at hc'
        split_ifs at hc' with hb
        · rw [← C_1] at hc'; rw [PolynomialRingsNs590.mvpoly_poly_supp_eq_zero_lem_12 hc', ← hb]; simp
        · simp at hc'
      · exact LinearRecurrenceNs54.mvpoly_poly_eq_lem_20
  have h := supp_coeff_iff_of_mvpoly_poly_lem.1 (hW v.2 le_rfl) a c (by rw [witt_teichmuller_poly_eq_lem_2] at hc; exact hc)
  have h' : ((Finsupp.weight (sumDef_514 p) c + a : ℕ) : ℤ) = ((sumDef_514 p v : ℕ) : ℤ) := by
    rw [h]; simp [sumDef_514]
  exact_mod_cast h'
def deriv_sum_eq_of_coeff_lem (i : Fin n) : Derivation k (MvPolynomial (V n) k) (MvPolynomial (V n) k) where
  toFun P := (shift p k i P).coeff 1
  map_add' P Q := by simp
  map_smul' c P := by simp
  map_one_eq_zero' := by simp [Polynomial.coeff_one]
  leibniz' P Q := by
    show (shift p k i (P * Q)).coeff 1 = P • (shift p k i Q).coeff 1 + Q • (shift p k i P).coeff 1
    rw [map_mul, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
    simp [mvpoly_poly_coeff_eq_lem_138, smul_eq_mul]
    ring

theorem witt_subspace_prop_of_mvpoly_poly_lem_238 (i : Fin n) (P : MvPolynomial (V n) k) :
    deriv_sum_eq_of_coeff_lem (p := p) i P = (shift p k i P).coeff 1 := rfl
end WittSubspaceNs810

theorem witt_subspace_prop_lem_334 [CharP k p] [PerfectRing k p] :
    HasHasseSchmidtDerivationKernel (sumDef_514 p) (wittPrimeDef_6 (n := n)) (fun i => shift p k i) := by
  refine ⟨fun v => pow_pos (Fact.out : Nat.Prime p).pos _, ?_,
    WittSubspaceNs810.mvpoly_poly_coeff_eq_lem_138,
    WittSubspaceNs810.hom, WittSubspaceNs810.coreArithmeticDef_100, ?_⟩
  · rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [wittPrimeDef_6] at h
    have ha := a.isLt
    have hc := c.isLt
    have supp_coeff_le_of_mvpoly_poly_lem_80 : b = d := by
      rcases lt_trichotomy b d with supp_coeff_le_of_mvpoly_poly_lem_80 | supp_coeff_le_of_mvpoly_poly_lem_80 | supp_coeff_le_of_mvpoly_poly_lem_80
      · exfalso; have : (b + 1) * n ≤ d * n := Nat.mul_le_mul_right _ supp_coeff_le_of_mvpoly_poly_lem_80; nlinarith
      · exact supp_coeff_le_of_mvpoly_poly_lem_80
      · exfalso; have : (d + 1) * n ≤ b * n := Nat.mul_le_mul_right _ supp_coeff_le_of_mvpoly_poly_lem_80; nlinarith
    subst supp_coeff_le_of_mvpoly_poly_lem_80
    exact Prod.ext (Fin.ext (Nat.add_left_cancel h)) rfl
  · intro F hF
    by_contra core_arithmetic_eq_lem_7230
    push_neg at core_arithmetic_eq_lem_7230
    refine irred_not_of_mvpoly_poly_lem (p := p) (fun v => ?_) hF
    refine deriv_eq_zero_of_mvpoly_poly_lem_28 v.1 (WittSubspaceNs810.deriv_sum_eq_of_coeff_lem (p := p) v.1) ?_ ?_ ?_
      (by rw [WittSubspaceNs810.witt_subspace_prop_of_mvpoly_poly_lem_238]; exact core_arithmetic_eq_lem_7230 v.1) v.2
    · intro u hu
      simp [WittSubspaceNs810.witt_subspace_prop_of_mvpoly_poly_lem_238, WittSubspaceNs810.witt_teichmuller_poly_eq_lem_2, hu, WittSubspaceNs810.witt_poly_coeff_eq_lem]
    · simp [WittSubspaceNs810.witt_subspace_prop_of_mvpoly_poly_lem_238, WittSubspaceNs810.witt_teichmuller_poly_eq_lem_2, WittSubspaceNs810.witt_poly_coeff_eq_lem,
        WittVector.add_coeff_zero, WittVector.teichmuller_coeff_zero]
    · intro j hj
      have := witt_teichmuller_poly_eq_zero_lem_2 (p := p) (threeSiteGhzOrWittVar p k v.1) j hj
      simpa [WittSubspaceNs810.witt_subspace_prop_of_mvpoly_poly_lem_238, WittSubspaceNs810.witt_teichmuller_poly_eq_lem_2, threeSiteGhzOrWittVar] using this
end WittJetPolynomials
