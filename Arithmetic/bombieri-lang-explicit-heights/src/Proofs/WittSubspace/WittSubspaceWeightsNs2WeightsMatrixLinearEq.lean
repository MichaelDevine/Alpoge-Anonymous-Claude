module
public import Proofs.WittSubspace.WittSubspaceWeightsNs4SubmodulePred8

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4.WittSubspaceWeightsNs2
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4
open MvPolynomial WittJetPolynomials PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial
open scoped TensorProduct

section weights
variable {σ τ R : Type} [CommRing R]

theorem matrix_linear_eq_lem_7436 (w : τ → ℕ) (f : σ → τ) (a : σ →₀ ℕ) :
    Finsupp.weight w (Finsupp.mapDomain f a) = Finsupp.weight (w ∘ f) a := by
  simp only [Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index (h := fun i c => c • w i) (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  rfl

theorem witt_subspace_prop_lem_426 {w : σ → ℕ} {N : ℕ} {a : σ →₀ ℕ} (h : Finsupp.weight w a ≤ N) (c : R) :
    PolynomialRingsNs1934 w N (monomial a c) := fun b hb => by
  classical
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  exact h

theorem witt_subspace_prop_of_mvpoly_poly_lem_176 {w : τ → ℕ} (f : σ → τ) {N : ℕ} {P : MvPolynomial σ R} (h : PolynomialRingsNs1934 (w ∘ f) N P) :
    PolynomialRingsNs1934 w N (rename f P) := by
  rw [P.as_sum, map_sum]
  refine PolynomialRingsNs1934.core_arithmetic_prop_lem_8 fun b hb => ?_
  rw [rename_monomial]
  exact witt_subspace_prop_lem_426 (by rw [matrix_linear_eq_lem_7436]; exact h b hb) _

theorem mvpoly_poly_tot_deg_le_lem_212 (P : MvPolynomial σ R) : PolynomialRingsNs1934 (0 : σ → ℕ) 0 P := fun a _ => by
  simp [Finsupp.weight_apply]

theorem witt_subspace_prop_of_mvpoly_poly_lem_216 {D : ℕ} {P : MvPolynomial σ R} (h : P.totalDegree ≤ D) :
    PolynomialRingsNs1934 (1 : σ → ℕ) D P := fun b hb => by
  have := (le_totalDegree hb).trans h
  simpa [Finsupp.weight_apply] using this
theorem tot_deg_le_of_mvpoly_poly_lem_326 {S : Type} [CommRing S] (f : R →+* S) (P : MvPolynomial σ R) :
    (P.map f).totalDegree ≤ P.totalDegree := Finset.sup_mono (support_map_subset f P)

end weights

section lift
variable {K : Type} [Field K] {R G τ : Type} [CommRing R] [Algebra K R]

theorem mvpoly_poly_eq_lem_1646 (gen : G → R) (D κ : ℕ) (w : τ → ℕ) (IsAbsExistsPred146 : MvPolynomial τ R)
    (hc : ∀ a, IsAbsExistsPred146.coeff a ∈ (restrictTotalDegree G K D).map (aeval gen).toLinearMap) (hw : PolynomialRingsNs1934 w κ IsAbsExistsPred146) :
    ∃ R' : MvPolynomial (G ⊕ τ) K, PolynomialRingsNs1934 (Sum.elim 1 0) D R' ∧ PolynomialRingsNs1934 (Sum.elim 0 w) κ R' ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (y : τ → A),
        aeval (Sum.elim (fun x => f (gen x)) y) R' = eval₂ f.toRingHom y IsAbsExistsPred146 := by
  choose L hL h_step_hyp_41426 using fun a => Submodule.mem_map.1 (hc a)
  refine ⟨∑ a ∈ IsAbsExistsPred146.support, rename Sum.inl (L a) * rename Sum.inr (monomial a 1), ?_, ?_, ?_⟩
  · refine PolynomialRingsNs1934.core_arithmetic_prop_lem_8 fun a _ => ?_
    have h1 : PolynomialRingsNs1934 (Sum.elim (1 : G → ℕ) (0 : τ → ℕ) ∘ Sum.inl) D (L a) := by
      rw [Sum.elim_comp_inl]
      exact witt_subspace_prop_of_mvpoly_poly_lem_216 ((mem_restrictTotalDegree _ _ _).1 (hL a))
    have h2 : PolynomialRingsNs1934 (Sum.elim (1 : G → ℕ) (0 : τ → ℕ) ∘ Sum.inr) 0 (monomial a (1 : K)) := by
      rw [Sum.elim_comp_inr]
      exact mvpoly_poly_tot_deg_le_lem_212 _
    simpa using (witt_subspace_prop_of_mvpoly_poly_lem_176 Sum.inl h1).mul (witt_subspace_prop_of_mvpoly_poly_lem_176 Sum.inr h2)
  · refine PolynomialRingsNs1934.core_arithmetic_prop_lem_8 fun a ha => ?_
    have h1 : PolynomialRingsNs1934 (Sum.elim (0 : G → ℕ) w ∘ Sum.inl) 0 (L a) := by
      rw [Sum.elim_comp_inl]
      exact mvpoly_poly_tot_deg_le_lem_212 _
    have h2 : PolynomialRingsNs1934 (Sum.elim (0 : G → ℕ) w ∘ Sum.inr) κ (monomial a (1 : K)) := by
      rw [Sum.elim_comp_inr]
      exact witt_subspace_prop_lem_426 (hw a ha) _
    simpa using (witt_subspace_prop_of_mvpoly_poly_lem_176 Sum.inl h1).mul (witt_subspace_prop_of_mvpoly_poly_lem_176 Sum.inr h2)
  · intro A _ _ f y
    rw [eval₂_eq, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, aeval_rename, aeval_rename, Sum.elim_comp_inl, Sum.elim_comp_inr, aeval_monomial, map_one,
      one_mul, ← comp_aeval_apply, ← h_step_hyp_41426 a]
    rfl
end lift

section level
variable {p : ℕ} [Fact p.Prime]

theorem witt_eq_lem_240 {S : Type} [CommRing S] {n : ℕ} (x : TruncatedWittVector p n S) :
    WittVector.truncate n x.out = x :=
  TruncatedWittVector.truncateFun_out x

theorem coeff_eq_of_witt_lem_26 {S : Type} [CommRing S] {m : ℕ} (x : TruncatedWittVector p (m + 1) S) :
    x.out.coeff 0 = x.coeff 0 := by
  simpa using TruncatedWittVector.coeff_out x 0

theorem witt_coeff_eq_lem_8 {S : Type} [CommRing S] {m : ℕ} (x : WittVector p S) :
    (WittVector.truncate (m + 1) x).coeff 0 = x.coeff 0 := by
  rw [WittVector.coeff_truncate]
  rfl

variable (p) in
def IsWittSubspaceLtPred (S : Type) [CommRing S] (m : ℕ) : TruncatedWittVector p (m + 1) S →+* S where
  toFun x := x.coeff 0
  map_one' := by
    rw [← map_one (WittVector.truncate (p := p) (R := S) (m + 1)), witt_coeff_eq_lem_8, WittVector.one_coeff_zero]
  map_mul' x y := by
    obtain ⟨a, rfl⟩ := WittVector.truncate_surjective (p := p) (R := S) (m + 1) x
    obtain ⟨b, rfl⟩ := WittVector.truncate_surjective (p := p) (R := S) (m + 1) y
    rw [← map_mul, witt_coeff_eq_lem_8, witt_coeff_eq_lem_8, witt_coeff_eq_lem_8, WittVector.mul_coeff_zero]
  map_zero' := TruncatedWittVector.coeff_zero p (m + 1) S 0
  map_add' x y := by
    obtain ⟨a, rfl⟩ := WittVector.truncate_surjective (p := p) (R := S) (m + 1) x
    obtain ⟨b, rfl⟩ := WittVector.truncate_surjective (p := p) (R := S) (m + 1) y
    rw [← map_add, witt_coeff_eq_lem_8, witt_coeff_eq_lem_8, witt_coeff_eq_lem_8, WittVector.add_coeff_zero]
end level

section frames
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
variable {Λ 𝒜 G B : Type} [CommRing Λ] [CommRing 𝒜] [Algebra Λ 𝒜] [Algebra Λ K] {s g ρ : ℕ}

variable (K) in
abbrev mvpolyPolyDef_20 : 𝒜 →ₐ[Λ] K ⊗[Λ] 𝒜 := Algebra.TensorProduct.includeRight

theorem witt_subspace_eq_of_mvpoly_poly_lem_54 {ν : Type} (y : ν → 𝒜) (P : MvPolynomial ν Λ) :
    eval₂ ((algebraMap K (K ⊗[Λ] 𝒜)).comp (algebraMap Λ K)) (fun i => mvpolyPolyDef_20 (Λ := Λ) K (y i)) P = mvpolyPolyDef_20 K (aeval y P) := by
  rw [comp_aeval_apply, aeval_def]
  congr 1

theorem witt_subspace_eq_of_mvpoly_poly_lem_312 {ν : Type} (y : ν → 𝒜) (P : MvPolynomial ν Λ) :
    aeval (fun i => mvpolyPolyDef_20 (Λ := Λ) K (y i)) (P.map (algebraMap Λ K)) = mvpolyPolyDef_20 K (aeval y P) := by
  rw [aeval_def, eval₂_map, witt_subspace_eq_of_mvpoly_poly_lem_54]

theorem witt_subspace_eq_of_witt_mvpoly_lem_16 (σ : Λ →+* WittVector p K) (hσ : ∀ c, algebraMap Λ K c = (σ c).coeff 0) {ν : Type}
    (y : ν → 𝒜) (P : MvPolynomial ν Λ) :
    wittWittMvpolyDef_10 p K (fun i => mvpolyPolyDef_20 (Λ := Λ) K (y i)) (P.map σ) = mvpolyPolyDef_20 K (aeval y P) := by
  rw [wittWittMvpolyDef_10, eval₂_map, ← witt_subspace_eq_of_mvpoly_poly_lem_54]
  congr 1
  exact RingHom.ext fun c => by
    show algebraMap K (K ⊗[Λ] 𝒜) ((σ c).coeff 0) = algebraMap K (K ⊗[Λ] 𝒜) (algebraMap Λ K c)
    rw [hσ]

theorem witt_subspace_eq_lem_1562 (M : WittSubspaceNs1086 Λ 𝒜 s g ρ G B) (β : B) :
    (fun o : Option (Fin s) => o.elim (mvpolyPolyDef_20 (Λ := Λ) K (M.gen (M.fr (M.par β) (M.pos β))))
      fun i => mvpolyPolyDef_20 (Λ := Λ) K (M.gen (M.fr β i))) =
      fun o => mvpolyPolyDef_20 (Λ := Λ) K (M.gen (o.elim (M.fr (M.par β) (M.pos β)) (M.fr β))) := by
  funext o
  cases o <;> rfl

def wittCoeffDef_8 (M : WittSubspaceNs1086 Λ 𝒜 s g ρ G B) (σ : Λ →+* WittVector p K) (hσ : ∀ c, algebraMap Λ K c = (σ c).coeff 0)
    {H : ℕ} (Φ : PolynomialRingsLemmasNs K (K ⊗[Λ] 𝒜) s H) (hgen : ∀ x, mvpolyPolyDef_20 K (M.gen x) ∈ Φ.F 1) : WittSubspaceNs32 p K Φ g B where
  ξ β i := mvpolyPolyDef_20 K (M.gen (M.fr β i))
  val_fld_48 β i := mvpolyPolyDef_20 K (M.gen (M.fr' β i))
  inv β i := ⟨by rw [← map_mul, M.inv, map_one], hgen _, hgen _⟩
  root := M.root
  par := M.par
  rk := M.rk
  finrank_le_lem_280 := M.finrank_le_lem_280
  nat_deg_prop_of_poly_coeff_lem_2 := M.nat_deg_prop_of_poly_coeff_lem_2
  pos := M.pos
  E β h :=
    { i₀ := M.pos β
      P := (M.P β).map σ
      u := mvpolyPolyDef_20 K (M.gen (M.u β))
      u' := mvpolyPolyDef_20 K (M.gen (M.u' β))
      deg := (tot_deg_le_of_mvpoly_poly_lem_326 _ _).trans_lt (M.deg β)
      mem := ⟨hgen _, fun _ => hgen _, hgen _, hgen _⟩
      zero := by rw [witt_subspace_eq_lem_1562, witt_subspace_eq_of_witt_mvpoly_lem_16 σ hσ, (M.rel β h).1, map_zero]
      hu := by rw [witt_subspace_eq_lem_1562, pderiv_map, witt_subspace_eq_of_witt_mvpoly_lem_16 σ hσ, ← map_mul, (M.rel β h).2.1, map_one]
      hu' := by rw [witt_subspace_eq_lem_1562, pderiv_map, witt_subspace_eq_of_witt_mvpoly_lem_16 σ hσ, ← map_mul, (M.rel β h).2.2, map_one] }
  step β h := ⟨(M.step β h).1, rfl, fun i hi => by simp only [(M.step β h).2 i hi]⟩
  jac β := mvpolyPolyDef_20 K (M.jac β)
  prod_eq_lem_36 := by rw [M.prod_eq_lem_36, map_one]
  prod_eq_lem_146 β h := by
    have key : M.jac β = M.jac (M.par β) * -(M.gen (M.u β) *
        aeval (fun o : Option (Fin s) => M.gen (o.elim (M.fr (M.par β) (M.pos β)) (M.fr β)))
          (pderiv (some (M.pos β)) (M.P β))) := by
      linear_combination (-M.jac β) * (M.rel β h).2.2 +
        aeval (fun o : Option (Fin s) => M.gen (o.elim (M.fr (M.par β) (M.pos β)) (M.fr β)))
          (pderiv (some (M.pos β)) (M.P β)) * M.prod_eq_lem_146 β h
    show mvpolyPolyDef_20 K (M.jac β) = mvpolyPolyDef_20 K (M.jac (M.par β)) * -(mvpolyPolyDef_20 K (M.gen (M.u β)) *
      wittWittMvpolyDef_10 p K (fun o : Option (Fin s) => o.elim (mvpolyPolyDef_20 K (M.gen (M.fr (M.par β) (M.pos β))))
        fun i => mvpolyPolyDef_20 K (M.gen (M.fr β i))) (pderiv (some (M.pos β)) ((M.P β).map σ)))
    rw [witt_subspace_eq_lem_1562, pderiv_map, witt_subspace_eq_of_witt_mvpoly_lem_16 σ hσ, key, map_mul, map_neg, map_mul]

theorem witt_subspace_eq_lem_2958 (S : Type) [CommRing S] [Algebra K S] [Algebra Λ S] [IsScalarTower Λ K S]
    (φ : 𝒜 →ₐ[Λ] S) (a : 𝒜) : AlgHom.liftEquiv Λ K 𝒜 S φ (mvpolyPolyDef_20 K a) = φ a := by
  show AlgHom.liftEquiv Λ K 𝒜 S φ ((1 : K) ⊗ₜ[Λ] a) = φ a
  rw [AlgHom.liftEquiv_tmul, one_smul]

def wittCoeffDef_20 (σ : Λ →+* WittVector p K) (hσ : ∀ c, algebraMap Λ K c = (σ c).coeff 0) (S : Type)
    [CommRing S] [Algebra K S] [Algebra Λ S] [IsScalarTower Λ K S] (m : ℕ)
    (χ : 𝒜 →+* TruncatedWittVector p (m + 1) S)
    (hχ : ∀ c, χ (algebraMap Λ 𝒜 c) = WittVector.truncate (m + 1) (WittVector.map (algebraMap K S) (σ c))) :
    𝒜 →ₐ[Λ] S :=
  { (IsWittSubspaceLtPred p S m).comp χ with
    commutes' := fun c => by
      show IsWittSubspaceLtPred p S m (χ (algebraMap Λ 𝒜 c)) = algebraMap Λ S c
      rw [hχ, IsScalarTower.algebraMap_apply Λ K S, hσ]
      exact (witt_coeff_eq_lem_8 _).trans (WittVector.map_coeff _ _ _) }

def wittCoeffDef_12 (M : WittSubspaceNs1086 Λ 𝒜 s g ρ G B) (σ : Λ →+* WittVector p K) (hσ : ∀ c, algebraMap Λ K c = (σ c).coeff 0)
    {H : ℕ} (Φ : PolynomialRingsLemmasNs K (K ⊗[Λ] 𝒜) s H) (hgen : ∀ x, mvpolyPolyDef_20 K (M.gen x) ∈ Φ.F 1) (m : ℕ) (S : Type) [CommRing S]
    [Algebra K S] [Algebra Λ S] [IsScalarTower Λ K S] (χ : 𝒜 →+* TruncatedWittVector p (m + 1) S)
    (hχ : ∀ c, χ (algebraMap Λ 𝒜 c) = WittVector.truncate (m + 1) (WittVector.map (algebraMap K S) (σ c))) :
    (wittCoeffDef_8 M σ hσ Φ hgen).ArtinGaloisNs1088 p K m S where
  f := AlgHom.liftEquiv Λ K 𝒜 S (wittCoeffDef_20 σ hσ S m χ hχ)
  x β i := (χ (M.gen (M.fr β i))).out
  core_arithmetic_eq_of_matrix_lem_476 β i := by
    rw [coeff_eq_of_witt_lem_26]
    exact (witt_subspace_eq_lem_2958 (K := K) S (wittCoeffDef_20 σ hσ S m χ hχ) (M.gen (M.fr β i))).symm
  statement_type_bridge β hβ i hi j _ := by
    show (χ (M.gen (M.fr (M.par β) i))).out.coeff j = (χ (M.gen (M.fr β i))).out.coeff j
    rw [(M.step β hβ).2 i hi]
  rel β h j hj := by
    have h2 : (⇑(WittVector.truncate (m + 1)) ∘ fun o : Option (Fin s) =>
        o.elim ((χ (M.gen (M.fr (M.par β) (M.pos β)))).out) fun i => (χ (M.gen (M.fr β i))).out) =
        ⇑χ ∘ fun o => M.gen (o.elim (M.fr (M.par β) (M.pos β)) (M.fr β)) := by
      funext o
      cases o <;> exact witt_eq_lem_240 _
    have h1 : (WittVector.truncate (m + 1)).comp ((WittJetPolynomials.IsAbelianHeightsLePred24 p K S).comp σ) = χ.comp (algebraMap Λ 𝒜) :=
      RingHom.ext fun c => (hχ c).symm
    have ht : WittVector.truncate (m + 1) (wittWittMvpolyDef p K (fun o : Option (Fin s) =>
        o.elim ((χ (M.gen (M.fr (M.par β) (M.pos β)))).out) fun i => (χ (M.gen (M.fr β i))).out)
        ((M.P β).map σ)) = 0 := by
      rw [wittWittMvpolyDef, eval₂_map, eval₂_comp_left, h1, h2, ← eval₂_comp_left, ← aeval_def, (M.rel β h).1, map_zero]
    have := congrArg (TruncatedWittVector.coeff ⟨j, Nat.lt_succ_of_le hj⟩) ht
    rw [WittVector.coeff_truncate, TruncatedWittVector.coeff_zero] at this
    exact this

theorem witt_subspace_prop_of_witt_coeff_lem_8 (M : WittSubspaceNs1086 Λ 𝒜 s g ρ G B) (σ : Λ →+* WittVector p K)
    (hσ : ∀ c, algebraMap Λ K c = (σ c).coeff 0) {H : ℕ} (Φ : PolynomialRingsLemmasNs K (K ⊗[Λ] 𝒜) s H)
    (hΦ : ∀ D, Φ.F D = (restrictTotalDegree G K D).map (aeval fun x => mvpolyPolyDef_20 K (M.gen x)).toLinearMap)
    (hgen : ∀ x, mvpolyPolyDef_20 K (M.gen x) ∈ Φ.F 1) {l m D κ κ' : ℕ} (Q : CoreArithmeticNs16 K fun _ : Fin s => m + 1)
    (q : ArtinGaloisNs2104 (K ⊗[Λ] 𝒜) s m) (β : B) {e : Fin s → ℤ} {ε N : ℕ}
    (hQ : ∀ (A : Type) [CommRing A] [Algebra K A] (z : (wittCoeffDef_8 M σ hσ Φ hgen).ArtinGaloisNs1088 p K m A),
      PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.ev K _ (z.x (wittCoeffDef_8 M σ hσ Φ hgen).root) Q =
        z.f ((wittCoeffDef_8 M σ hσ Φ hgen).jac β * ∏ i, (wittCoeffDef_8 M σ hσ Φ hgen).ξ β i) ^ (l * p ^ m) *
          eval₂ z.f.toRingHom (fun v => (z.x β v.1).coeff (v.2 + 1) *
            z.f ((wittCoeffDef_8 M σ hσ Φ hgen).val_fld_48 β v.1) ^ p ^ (v.2 + 1 : ℕ)) q)
    (hCF : IsSubmodulePropPred8 p K (Φ.F D) κ q e ε N) (hκ : κ ≤ κ') : M.IsWittPropPred p K σ l m D κ' Q β e ε N := by
  obtain ⟨IsAbsExistsPred146, h_le_hyp_12520, h_weighted_homog_hyp_12, h_step_hyp_20574⟩ := hCF
  obtain ⟨R', h_step_hyp_58304, h_step_hyp_39232, h_step_hyp_39530⟩ := mvpoly_poly_eq_lem_1646 (fun x => mvpolyPolyDef_20 K (M.gen x)) D κ (logDef_18 p) IsAbsExistsPred146
    (fun a => hΦ D ▸ h_le_hyp_12520 a) h_weighted_homog_hyp_12
  refine ⟨R', h_step_hyp_58304, h_step_hyp_39232.mono hκ, ?_⟩
  intro S _ _ χ u u' t hχ hu ht hx
  letI : Algebra Λ S := ((algebraMap K S).comp (algebraMap Λ K)).toAlgebra
  haveI : IsScalarTower Λ K S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let z := wittCoeffDef_12 M σ hσ Φ hgen m S χ hχ
  have hf : ∀ a, z.f (mvpolyPolyDef_20 K a) = (χ a).coeff 0 := fun a =>
    witt_subspace_eq_lem_2958 (K := K) S (wittCoeffDef_20 σ hσ S m χ hχ) a
  have hinv : ∀ i, ((χ (M.gen (M.fr β i))).out).coeff 0 * z.f (mvpolyPolyDef_20 K (M.gen (M.fr' β i))) = 1 := fun i => by
    rw [coeff_eq_of_witt_lem_26, hf]
    show IsWittSubspaceLtPred p S m (χ _) * IsWittSubspaceLtPred p S m (χ _) = 1
    rw [← map_mul, ← map_mul, M.inv, map_one, map_one]
  have hxj : ∀ i, ∀ j ≤ m, ((χ (M.gen (M.fr β i))).out * u ^ (-e i).toNat).coeff j =
      (u ^ (e i).toNat * u' i).coeff j := fun i j hj => by
    have h := congrArg (TruncatedWittVector.coeff ⟨j, Nat.lt_succ_of_le hj⟩)
      (show WittVector.truncate (m + 1) ((χ (M.gen (M.fr β i))).out * u ^ (-e i).toNat) =
        WittVector.truncate (m + 1) (u ^ (e i).toNat * u' i) by rw [map_mul, map_pow, witt_eq_lem_240, hx i])
    rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at h
  have h_step_hyp_260 := h_step_hyp_20574 S z.f (fun i => (χ (M.gen (M.fr β i))).out) u' u
    (fun i => z.f (mvpolyPolyDef_20 K (M.gen (M.fr' β i)))) t hinv hu ht hxj
  have h_step_hyp_25648 : z.f ((wittCoeffDef_8 M σ hσ Φ hgen).jac β * ∏ i, (wittCoeffDef_8 M σ hσ Φ hgen).ξ β i) = (χ (M.val_exists_lem β)).coeff 0 := by
    rw [← hf]
    show z.f (mvpolyPolyDef_20 K (M.jac β) * ∏ i, mvpolyPolyDef_20 K (M.gen (M.fr β i))) = z.f (mvpolyPolyDef_20 K (M.jac β * ∏ i, M.gen (M.fr β i)))
    rw [map_mul (mvpolyPolyDef_20 K), map_prod]
  have h_step_hyp_31988 : PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.ev K _ (fun i => (χ (M.gen (M.fr M.root i))).out) Q =
      (χ (M.val_exists_lem β)).coeff 0 ^ (l * p ^ m) * eval₂ z.f.toRingHom (fun v => ((χ (M.gen (M.fr β v.1))).out).coeff (v.2 + 1) *
        z.f (mvpolyPolyDef_20 K (M.gen (M.fr' β v.1))) ^ p ^ (v.2 + 1 : ℕ)) q := by
    rw [← h_step_hyp_25648]
    exact hQ S z
  have hG : (fun a => (χ (M.gen a)).coeff 0) = fun a => z.f (mvpolyPolyDef_20 K (M.gen a)) := funext fun a => (hf _).symm
  rw [h_step_hyp_31988, hG, h_step_hyp_39530 S z.f (wittDef_70 p u u' t), ← h_step_hyp_260]
  ring

end frames

theorem _root_.Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4.prime_eq_lem_22 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], IsWittSubspaceEqPred320 p K := by
  intro p _ K _ _ h_step_hyp_36448 h_step_hyp_56286 h_step_hyp_58720 h_step_hyp_54170 h_step_hyp_14114 Λ 𝒜 G B _ _ _ _ _ s g ρ l c' M σ hs hl hc'
  letI : Algebra Λ K := ((WittVector.constantCoeff (p := p) (R := K)).comp σ).toAlgebra
  have hσ : ∀ c, algebraMap Λ K c = (σ c).coeff 0 := fun _ => rfl
  have hg : 0 < g := Nat.lt_of_le_of_lt (Nat.zero_le _) (M.deg M.root)
  obtain ⟨Φ, hΦ⟩ := h_step_hyp_14114 s g ρ (K ⊗[Λ] 𝒜) G (fun i => mvpolyPolyDef_20 K (M.gen (M.fr M.root i))) (fun x => mvpolyPolyDef_20 K (M.gen x))
    (M.δ.map (algebraMap Λ K)) (fun a => mvpolyPolyDef_20 K (M.ω a)) (by rw [M.prop_fld_1652, map_one])
    (by rw [witt_subspace_eq_of_mvpoly_poly_lem_312]; exact M.tot_deg_le_fld_4.1.map _)
    ((tot_deg_le_of_mvpoly_poly_lem_326 _ _).trans M.tot_deg_le_fld_4.2) hg (fun x a => by
      obtain ⟨μ, hμ, heq⟩ := M.table x a
      refine ⟨fun b => (μ b).map (algebraMap Λ K),
        fun b => (tot_deg_le_of_mvpoly_poly_lem_326 _ _).trans (hμ b), ?_⟩
      simp only [witt_subspace_eq_of_mvpoly_poly_lem_312]
      rw [← map_mul, ← map_mul, heq, map_sum]
      simp only [map_mul])
  have hgen : ∀ x, mvpolyPolyDef_20 K (M.gen x) ∈ Φ.F 1 := fun x => by
    rw [hΦ]
    exact ⟨X x, (mem_restrictTotalDegree _ _ _).2 (by rw [totalDegree_X]), by simp⟩
  obtain ⟨Q, q, h_ne_zero_hyp_604, h_step_hyp_24324, hq, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := h_step_hyp_36448 s g ((ρ + 1) * g ^ s) l c' B (K ⊗[Λ] 𝒜) Φ (wittCoeffDef_8 M σ hσ Φ hgen) hs hg
    (by positivity) hl hc'
  refine ⟨Q, h_ne_zero_hyp_604, h_step_hyp_24324, fun β => ?_⟩
  obtain ⟨hqc, hqW, h_le_hyp_12776⟩ := hq β
  have h_step_hyp_38134 := fun (A : Type) [CommRing A] [Algebra K A] (z : (wittCoeffDef_8 M σ hσ Φ hgen).ArtinGaloisNs1088 p K (2 ^ l) A) => matrix_linear_eq_of_mvpoly_poly_lem_12 A z β
  refine ⟨witt_subspace_prop_of_witt_coeff_lem_8 M σ hσ Φ hΦ hgen Q (q β) β h_step_hyp_38134 (h_step_hyp_56286 _ s _ _ _ (q β) hqc hqW) ?_,
    fun e he => ?_, fun e => witt_subspace_prop_of_witt_coeff_lem_8 M σ hσ Φ hΦ hgen Q (q β) β h_step_hyp_38134
      (h_step_hyp_54170 _ s _ _ _ (q β) hqc hqW e) ?_⟩
  · nlinarith [Nat.zero_le ((2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l)]
  · obtain ⟨i₀, hi₀⟩ := he
    have h := h_step_hyp_58720 _ s _ _ _ (q β) hqc hqW e i₀ _ hi₀ (h_le_hyp_12776 e i₀)
    have artin_galois_exists_of_submodule_matrix_lem : ∀ a b c : ℕ, min (a * c) (b * c) = min a b * c := fun a b c => by
      rcases le_total a b with hab | hab
      · rw [min_eq_left hab, min_eq_left (Nat.mul_le_mul_right c hab)]
      · rw [min_eq_right hab, min_eq_right (Nat.mul_le_mul_right c hab)]
    rw [artin_galois_exists_of_submodule_matrix_lem] at h
    exact witt_subspace_prop_of_witt_coeff_lem_8 M σ hσ Φ hΦ hgen Q (q β) β h_step_hyp_38134 h (le_of_eq (by ring))
  · nlinarith [Nat.zero_le ((2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l)]

end Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4.WittSubspaceWeightsNs2
