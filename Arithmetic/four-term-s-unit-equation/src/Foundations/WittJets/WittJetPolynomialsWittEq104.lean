module
public import Foundations.WittJets.WittJetPolynomialsIdealEq354
public import Foundations.TensorSpectrum.WittJetPolynomialsMainArtinGaloisMem
public import Foundations.WittJets.WittJetPolynomialsCoeffEq724

@[expose] public section

noncomputable section
namespace WittJetPolynomials
open MvPolynomial
open scoped Polynomial ENNReal

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k]

namespace WittSubspaceNs810

theorem witt_eq_lem_104 {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] (f : B →+* C) (g : A →+* B)
    (x : WittVector p A) : WittVector.map f (WittVector.map g x) = WittVector.map (f.comp g) x := by
  ext j; simp

theorem witt_eq_lem_108 {A : Type*} [CommRing A] (f : A →+* A) (hf : ∀ x, f x = x) (x : WittVector p A) :
    WittVector.map f x = x := by
  ext j; simp [hf]

theorem mvpoly_poly_coeff_eq_lem_138 (i : Fin n) (P : MvPolynomial (V n) k) : (shift p k i P).coeff 0 = P := by
  let φ : (MvPolynomial (V n) k)[X] →ₐ[k] MvPolynomial (V n) k :=
    (Polynomial.aeval (0 : MvPolynomial (V n) k)).restrictScalars k
  have h := witt_eq_lem_238 φ (fun i' => WittVector.map Polynomial.C (threeSiteGhzOrWittVar p k i') +
    if i' = i then WittVector.teichmuller p Polynomial.X else 0) P
  have e : (fun i' => WittVector.map (φ : _ →+* _) (WittVector.map Polynomial.C (threeSiteGhzOrWittVar p k i') +
      if i' = i then WittVector.teichmuller p Polynomial.X else 0)) = threeSiteGhzOrWittVar p k := by
    funext i'
    rw [map_add, witt_eq_lem_104, witt_eq_lem_108]
    · split_ifs <;> simp [φ, WittVector.map_teichmuller]
    · intro x; simp [φ]
  rw [e, witt_subspace_eq_lem_1172] at h
  rw [Polynomial.coeff_zero_eq_eval_zero]
  refine Eq.trans ?_ h
  simp only [φ, AlgHom.restrictScalars_apply, Polynomial.coe_aeval_eq_eval]; rfl

end WittSubspaceNs810

theorem witt_subspace_eq_of_witt_mvpoly_lem_34 (z : Fin n → WittVector p k) (P : MvPolynomial (V n) k) :
    constantCoeff (trans z P) = ev k z P := by
  let ψ : MvPolynomial (V n) k →ₐ[k] k := MvPolynomial.aeval (R := k) (fun _ : V n => (0 : k))
  have h := witt_eq_lem_238 ψ (fun i => IsAbelianHeightsLePred24 p k _ (z i) + threeSiteGhzOrWittVar p k i) P
  have e : (fun i => WittVector.map (ψ : MvPolynomial (V n) k →+* k)
      (IsAbelianHeightsLePred24 p k _ (z i) + threeSiteGhzOrWittVar p k i)) = z := by
    funext i
    rw [map_add, witt_eq_lem_80]
    have : WittVector.map (ψ : MvPolynomial (V n) k →+* k) (threeSiteGhzOrWittVar p k i) = 0 := by
      ext j; simp [threeSiteGhzOrWittVar, ψ]
    rw [this, add_zero]
    exact WittSubspaceNs810.witt_eq_lem_108 _ (fun x => rfl) _
  rw [e] at h
  rw [← h, trans]
  simp [ψ]

theorem poly_eq_of_witt_lem (z : Fin n → WittVector p k) : ConvexMeasureNs1104 (fun i => shift p k i) (trans z) := by
  intro i P a
  have key : Polynomial.mapAlgHom (trans z) (shift p k i P) = shift p k i (trans z P) := by
    conv_lhs => rw [shift, witt_eq_lem_238]
    conv_rhs => rw [trans, witt_eq_lem_238]
    refine congrArg (fun z => ev k z P) ?_
    funext i'
    have h1 : WittVector.map ((Polynomial.mapAlgHom (trans z) : _ →ₐ[k] _) : _ →+* _)
        (WittVector.map Polynomial.C (threeSiteGhzOrWittVar p k i')) =
        WittVector.map Polynomial.C (IsAbelianHeightsLePred24 p k _ (z i') + threeSiteGhzOrWittVar p k i') := by
      rw [WittSubspaceNs810.witt_eq_lem_104, ← witt_mvpoly_poly_prop_lem_12 (k := k) (fun i => IsAbelianHeightsLePred24 p k _ (z i) + threeSiteGhzOrWittVar p k i) i',
        WittSubspaceNs810.witt_eq_lem_104]
      exact congrArg (fun f => WittVector.map f _) (RingHom.ext fun x => by simp; rfl)
    have h2 : WittVector.map ((shift p k i : _ →ₐ[k] _) : _ →+* _) (threeSiteGhzOrWittVar p k i') =
        WittVector.map Polynomial.C (threeSiteGhzOrWittVar p k i') +
          if i' = i then WittVector.teichmuller p Polynomial.X else 0 := by
      rw [shift, witt_mvpoly_poly_prop_lem_12]
    have h3 : WittVector.map Polynomial.C (IsAbelianHeightsLePred24 p k (MvPolynomial (V n) k) (z i')) =
        IsAbelianHeightsLePred24 p k (MvPolynomial (V n) k)[X] (z i') := by
      rw [IsAbelianHeightsLePred24, IsAbelianHeightsLePred24, WittSubspaceNs810.witt_eq_lem_104]; congr 1
    rw [map_add, map_add, h1, witt_eq_lem_80, h2, map_add, h3]
    split_ifs
    · rw [WittVector.map_teichmuller]; simp; ring
    · simp
  have := congrArg (fun G => G.coeff a) key
  simpa [Polynomial.coeff_map] using this

theorem witt_subspace_eq_of_witt_lem_70 (z : Fin n → WittVector p k) : CoreArithmeticNs1322 wittPrimeDef_6 (trans z) := by
  rintro ⟨i, j⟩
  let A := (supported k {u : V n | wittPrimeDef_6 u < wittPrimeDef_6 ((i, j) : V n)}).toSubring
  have hlt : ∀ l < j, wittPrimeDef_6 ((i, l) : V n) < wittPrimeDef_6 ((i, j) : V n) := by
    intro l hl; have := i.isLt; simp only [wittPrimeDef_6]; nlinarith
  have hc : ∀ l, (IsAbelianHeightsLePred24 p k (MvPolynomial (V n) k) (z i)).coeff l ∈ A := fun l => by
    simp only [IsAbelianHeightsLePred24, WittVector.map_coeff]; exact Subalgebra.algebraMap_mem _ _
  have hu : ∀ l < j, (threeSiteGhzOrWittVar p k i).coeff l ∈ A := fun l hl => by
    simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk]; exact (X_mem_supported).2 (hlt l hl)
  have h_eq_hyp_1168 := core_arithmetic_mem_lem_842 A j (fun l _ => hc l) hu
  have e : trans z (X ((i, j) : V n)) = (IsAbelianHeightsLePred24 p k _ (z i) + threeSiteGhzOrWittVar p k i).coeff j := by
    simp [trans, ideal_eq_lem_354]
  rw [e]
  have hX : (threeSiteGhzOrWittVar p k i).coeff j = X (i, j) := by simp [threeSiteGhzOrWittVar]
  have e2 : (IsAbelianHeightsLePred24 p k _ (z i) + threeSiteGhzOrWittVar p k i).coeff j - X (i, j) =
      ((IsAbelianHeightsLePred24 p k _ (z i) + threeSiteGhzOrWittVar p k i).coeff j - (IsAbelianHeightsLePred24 p k _ (z i)).coeff j - (threeSiteGhzOrWittVar p k i).coeff j) +
        (IsAbelianHeightsLePred24 p k _ (z i)).coeff j := by rw [hX]; ring
  rw [e2]; exact A.add_mem h_eq_hyp_1168 (hc j)

namespace WittSubspaceNs810

theorem witt_teichmuller_poly_eq_lem_2 (i : Fin n) (v : V n) : shift p k i (X v) =
    (WittVector.map Polynomial.C (threeSiteGhzOrWittVar p k v.1) +
      if v.1 = i then WittVector.teichmuller p Polynomial.X else 0).coeff v.2 := by
  simp [shift, ideal_eq_lem_354]

theorem witt_poly_coeff_eq_lem (i : Fin n) (j : ℕ) :
    (WittVector.map Polynomial.C (threeSiteGhzOrWittVar p k i)).coeff j = Polynomial.C (X (i, j)) := by
  simp [threeSiteGhzOrWittVar]

theorem witt_teichmuller_mvpoly_mem_lem_2 (s : Set (V n)) (l a : ℕ) :
    ((WittVector.teichmuller p (Polynomial.X : (MvPolynomial (V n) k)[X])).coeff l).coeff a ∈
      supported k s := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rw [WittVector.teichmuller_coeff_zero, Polynomial.coeff_X]
    split_ifs
    exacts [Subalgebra.one_mem _, Subalgebra.zero_mem _]
  · rw [WittVector.teichmuller_coeff_pos _ _ _ hl]; simp

theorem coreArithmeticDef_100 (i : Fin n) (v : V n) (a : ℕ) :
    (shift p k i (X v)).coeff a ∈ supported k {u | wittPrimeDef_6 u ≤ wittPrimeDef_6 v} := by
  obtain ⟨i', j⟩ := v
  rw [witt_teichmuller_poly_eq_lem_2]
  by_cases h : i' = i
  · subst h
    simp only [if_true]
    let s : Set (V n) := {u | wittPrimeDef_6 u < wittPrimeDef_6 ((i', j) : V n)}
    let B := Polynomial.liftsRing ((supported k s).toSubring.subtype)
    have h_step_hyp_6864 : ∀ G : (MvPolynomial (V n) k)[X], (∀ a, G.coeff a ∈ supported k s) → G ∈ B := by
      intro G hG
      rw [← Polynomial.lifts_iff_liftsRing, Polynomial.lifts_iff_coeff_lifts]
      intro a; exact ⟨⟨_, hG a⟩, rfl⟩
    have h_supp_coeff_mem_hyp : ∀ G ∈ B, ∀ a, G.coeff a ∈ supported k s := by
      intro G hG a
      rw [← Polynomial.lifts_iff_liftsRing, Polynomial.lifts_iff_coeff_lifts] at hG
      obtain ⟨⟨x, hx⟩, e⟩ := hG a
      rw [← e]; exact hx
    have hlt : ∀ l < j, wittPrimeDef_6 ((i', l) : V n) < wittPrimeDef_6 ((i', j) : V n) := by
      intro l hl; have := i'.isLt; simp only [wittPrimeDef_6]; nlinarith
    have ha : ∀ l < j, (WittVector.map Polynomial.C (threeSiteGhzOrWittVar p k i')).coeff l ∈ B := by
      intro l hl; apply h_step_hyp_6864; intro a
      rw [witt_poly_coeff_eq_lem, Polynomial.coeff_C]
      split_ifs
      exacts [(X_mem_supported).2 (hlt l hl), Subalgebra.zero_mem _]
    have hb : ∀ l < j, (WittVector.teichmuller p (Polynomial.X : (MvPolynomial (V n) k)[X])).coeff l ∈ B :=
      fun l _ => h_step_hyp_6864 _ fun a => witt_teichmuller_mvpoly_mem_lem_2 s l a
    have h_eq_hyp_1168 := h_supp_coeff_mem_hyp _ (core_arithmetic_mem_lem_842 B j ha hb) a
    have hmono : supported k s ≤ supported k {u | wittPrimeDef_6 u ≤ wittPrimeDef_6 ((i', j) : V n)} :=
      supported_mono fun u (hu : wittPrimeDef_6 u < _) => show wittPrimeDef_6 u ≤ _ from le_of_lt hu
    set x := WittVector.map Polynomial.C (threeSiteGhzOrWittVar p k i')
    set y := WittVector.teichmuller p (Polynomial.X : (MvPolynomial (V n) k)[X])
    have e : (x + y).coeff j = ((x + y).coeff j - x.coeff j - y.coeff j) + x.coeff j + y.coeff j := by
      ring
    rw [e, Polynomial.coeff_add, Polynomial.coeff_add]
    refine Subalgebra.add_mem _ (Subalgebra.add_mem _ (hmono (by simpa using h_eq_hyp_1168)) ?_)
      (witt_teichmuller_mvpoly_mem_lem_2 _ j a)
    rw [witt_poly_coeff_eq_lem, Polynomial.coeff_C]
    split_ifs
    exacts [(X_mem_supported).2 (show wittPrimeDef_6 _ ≤ wittPrimeDef_6 _ from le_rfl), Subalgebra.zero_mem _]
  · simp only [h, if_false, add_zero, witt_poly_coeff_eq_lem, Polynomial.coeff_C]
    split_ifs
    exacts [(X_mem_supported).2 (show wittPrimeDef_6 _ ≤ wittPrimeDef_6 _ from le_rfl), Subalgebra.zero_mem _]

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
  let Φ := mvpolyPolyDef_64 (k := k) (V n) (sumDef_514 p)
  have hx : LinearRecurrenceNs54 Φ 1 v.2 (WittVector.map Polynomial.C (threeSiteGhzOrWittVar p k v.1)) := by
    intro j _
    rw [witt_poly_coeff_eq_lem, supp_coeff_iff_of_mvpoly_poly_lem]
    intro a c hc
    rw [Polynomial.coeff_C] at hc
    split_ifs at hc with h
    · subst h; rw [PolynomialRingsNs590.polynomial_rings_eq_of_mvpoly_poly_lem_1124 hc, PolynomialRingsNs590.witt_subspace_eq_lem_186]; simp [sumDef_514]
    · simp at hc
  have hy : LinearRecurrenceNs54 Φ 1 v.2 (if v.1 = i then WittVector.teichmuller p
      (Polynomial.X : (MvPolynomial (V n) k)[X]) else 0) := by
    split_ifs
    · apply LinearRecurrenceNs54.witt_teichmuller_prop_lem_4
      rw [supp_coeff_iff_of_mvpoly_poly_lem]
      intro a c hc
      rw [Polynomial.coeff_X] at hc
      split_ifs at hc with h
      · subst h; rw [← C_1] at hc; rw [PolynomialRingsNs590.mvpoly_poly_supp_eq_zero_lem_12 hc]; simp
      · simp at hc
    · exact LinearRecurrenceNs54.mvpoly_poly_eq_lem_20
  have := (hx.add hy) v.2 le_rfl
  rw [← witt_teichmuller_poly_eq_lem_2, supp_coeff_iff_of_mvpoly_poly_lem] at this
  intro c hc
  have h := this a c hc
  simp only [one_mul] at h
  exact_mod_cast h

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
    HasHasseSchmidtDerivationKernel (sumDef_514 p) (wittPrimeDef_6 (n := n)) (fun i => shift p k i) where
  prop_fld_66 v := pow_pos (Fact.out : p.Prime).pos _
  tensor_liouville_lt_lem_4 := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    change a * n + i = b * n + j at h
    have hi := i.isLt; have hj := j.isLt
    have h1 : a = b := by
      have : (a * n + i) / n = (b * n + j) / n := congrArg (· / n) h
      rwa [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi, zero_add,
        Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, zero_add] at this
    subst h1
    have : (i : ℕ) = j := by omega
    exact Prod.ext (Fin.ext this) rfl
  zero i P := WittSubspaceNs810.mvpoly_poly_coeff_eq_lem_138 i P
  hom i v a := WittSubspaceNs810.hom i v a
  supp i v a := WittSubspaceNs810.coreArithmeticDef_100 i v a
  ker F hF := by
    by_contra core_arithmetic_eq_lem_7230
    push Not at core_arithmetic_eq_lem_7230
    apply irred_not_of_mvpoly_poly_lem (p := p) _ hF
    rintro ⟨i, j⟩
    refine deriv_eq_zero_of_mvpoly_poly_lem_28 i (WittSubspaceNs810.deriv_sum_eq_of_coeff_lem (p := p) i) ?_ ?_ ?_ (core_arithmetic_eq_lem_7230 i) j
    · intro v core_arithmetic_eq_lem_15176
      rw [WittSubspaceNs810.witt_subspace_prop_of_mvpoly_poly_lem_238, WittSubspaceNs810.witt_teichmuller_poly_eq_lem_2]
      simp [core_arithmetic_eq_lem_15176]
    · rw [WittSubspaceNs810.witt_subspace_prop_of_mvpoly_poly_lem_238, WittSubspaceNs810.witt_teichmuller_poly_eq_lem_2]
      simp [WittVector.add_coeff_zero]
    · intro j hj
      have h := witt_teichmuller_poly_eq_zero_lem_2 (threeSiteGhzOrWittVar p k i) j hj
      refine Eq.trans ?_ h
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [WittSubspaceNs810.witt_subspace_prop_of_mvpoly_poly_lem_238, WittSubspaceNs810.witt_teichmuller_poly_eq_lem_2]
      simp [threeSiteGhzOrWittVar]

end WittJetPolynomials
