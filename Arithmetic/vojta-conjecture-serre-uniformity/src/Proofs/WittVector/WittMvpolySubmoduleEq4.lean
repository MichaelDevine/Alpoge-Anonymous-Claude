module
public import Proofs.WittVector.WittMvpolySubmodule55

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs5246.WittMvpolyNs2
open aux_sym_5167.aux_sym_10678.AuxNs5246
open MvPolynomial aux_sym_6310 aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.aux_sym_10678.AuxNs27
open scoped TensorProduct

section weights
variable {σ τ R : Type} [CommRing R]

theorem aux_eq_lem_8657 (w : τ → ℕ) (f : σ → τ) (a : σ →₀ ℕ) :
    Finsupp.weight w (Finsupp.mapDomain f a) = Finsupp.weight (w ∘ f) a := by
  simp only [Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index (h := fun i c => c • w i) (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  rfl

theorem aux_lem_14075 {w : σ → ℕ} {N : ℕ} {a : σ →₀ ℕ} (h : Finsupp.weight w a ≤ N) (c : R) :
    AuxNs5760 w N (monomial a c) := fun b hb => by
  classical
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  exact h

theorem aux_lem_18610 {w : τ → ℕ} (f : σ → τ) {N : ℕ} {P : MvPolynomial σ R} (h : AuxNs5760 (w ∘ f) N P) :
    AuxNs5760 w N (rename f P) := by
  rw [P.as_sum, map_sum]
  refine AuxNs5760.aux_sym_39 fun b hb => ?_
  rw [rename_monomial]
  exact aux_lem_14075 (by rw [aux_eq_lem_8657]; exact h b hb) _

theorem of_mvpoly_lem_332 (P : MvPolynomial σ R) : AuxNs5760 (0 : σ → ℕ) 0 P := fun a _ => by
  simp [Finsupp.weight_apply]

theorem of_mvpoly_lem_274 {D : ℕ} {P : MvPolynomial σ R} (h : P.totalDegree ≤ D) :
    AuxNs5760 (1 : σ → ℕ) D P := fun b hb => by
  have := (le_totalDegree hb).trans h
  simpa [Finsupp.weight_apply] using this
theorem mvpoly_le_of_ring_hom_lem_4 {S : Type} [CommRing S] (f : R →+* S) (P : MvPolynomial σ R) :
    (P.map f).totalDegree ≤ P.totalDegree := Finset.sup_mono (support_map_subset f P)

end weights

section lift
variable {K : Type} [Field K] {R G τ : Type} [CommRing R] [Algebra K R]

theorem alg_hom_eq_of_coeff_lem (gen : G → R) (D κ : ℕ) (w : τ → ℕ) (aux_sym_4259 : MvPolynomial τ R)
    (hc : ∀ a, aux_sym_4259.coeff a ∈ (restrictTotalDegree G K D).map (aeval gen).toLinearMap) (hw : AuxNs5760 w κ aux_sym_4259) :
    ∃ R' : MvPolynomial (G ⊕ τ) K, AuxNs5760 (Sum.elim 1 0) D R' ∧ AuxNs5760 (Sum.elim 0 w) κ R' ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (y : τ → A),
        aeval (Sum.elim (fun x => f (gen x)) y) R' = eval₂ f.toRingHom y aux_sym_4259 := by
  choose L hL h_step_36575 using fun a => Submodule.mem_map.1 (hc a)
  refine ⟨∑ a ∈ aux_sym_4259.support, rename Sum.inl (L a) * rename Sum.inr (monomial a 1), ?_, ?_, ?_⟩
  · refine AuxNs5760.aux_sym_39 fun a _ => ?_
    have h1 : AuxNs5760 (Sum.elim (1 : G → ℕ) (0 : τ → ℕ) ∘ Sum.inl) D (L a) := by
      rw [Sum.elim_comp_inl]
      exact of_mvpoly_lem_274 ((mem_restrictTotalDegree _ _ _).1 (hL a))
    have h2 : AuxNs5760 (Sum.elim (1 : G → ℕ) (0 : τ → ℕ) ∘ Sum.inr) 0 (monomial a (1 : K)) := by
      rw [Sum.elim_comp_inr]
      exact of_mvpoly_lem_332 _
    simpa using (aux_lem_18610 Sum.inl h1).mul (aux_lem_18610 Sum.inr h2)
  · refine AuxNs5760.aux_sym_39 fun a ha => ?_
    have h1 : AuxNs5760 (Sum.elim (0 : G → ℕ) w ∘ Sum.inl) 0 (L a) := by
      rw [Sum.elim_comp_inl]
      exact of_mvpoly_lem_332 _
    have h2 : AuxNs5760 (Sum.elim (0 : G → ℕ) w ∘ Sum.inr) κ (monomial a (1 : K)) := by
      rw [Sum.elim_comp_inr]
      exact aux_lem_14075 (hw a ha) _
    simpa using (aux_lem_18610 Sum.inl h1).mul (aux_lem_18610 Sum.inr h2)
  · intro A _ _ f y
    rw [eval₂_eq, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, aeval_rename, aeval_rename, Sum.elim_comp_inl, Sum.elim_comp_inr, aeval_monomial, map_one,
      one_mul, ← comp_aeval_apply, ← h_step_36575 a]
    rfl
end lift

section level
variable {p : ℕ} [Fact p.Prime]

theorem witt_eq_lem_37 {S : Type} [CommRing S] {n : ℕ} (x : TruncatedWittVector p n S) :
    WittVector.truncate n x.out = x :=
  TruncatedWittVector.truncateFun_out x

theorem coeff_eq_lem_52 {S : Type} [CommRing S] {m : ℕ} (x : TruncatedWittVector p (m + 1) S) :
    x.out.coeff 0 = x.coeff 0 := by
  simpa using TruncatedWittVector.coeff_out x 0

theorem witt_coeff_eq_lem_4 {S : Type} [CommRing S] {m : ℕ} (x : WittVector p S) :
    (WittVector.truncate (m + 1) x).coeff 0 = x.coeff 0 := by
  rw [WittVector.coeff_truncate]
  rfl

variable (p) in
def aux_decl_236 (S : Type) [CommRing S] (m : ℕ) : TruncatedWittVector p (m + 1) S →+* S where
  toFun x := x.coeff 0
  map_one' := by
    rw [← map_one (WittVector.truncate (p := p) (R := S) (m + 1)), witt_coeff_eq_lem_4, WittVector.one_coeff_zero]
  map_mul' x y := by
    obtain ⟨a, rfl⟩ := WittVector.truncate_surjective (p := p) (R := S) (m + 1) x
    obtain ⟨b, rfl⟩ := WittVector.truncate_surjective (p := p) (R := S) (m + 1) y
    rw [← map_mul, witt_coeff_eq_lem_4, witt_coeff_eq_lem_4, witt_coeff_eq_lem_4, WittVector.mul_coeff_zero]
  map_zero' := TruncatedWittVector.coeff_zero p (m + 1) S 0
  map_add' x y := by
    obtain ⟨a, rfl⟩ := WittVector.truncate_surjective (p := p) (R := S) (m + 1) x
    obtain ⟨b, rfl⟩ := WittVector.truncate_surjective (p := p) (R := S) (m + 1) y
    rw [← map_add, witt_coeff_eq_lem_4, witt_coeff_eq_lem_4, witt_coeff_eq_lem_4, WittVector.add_coeff_zero]
end level

section frames
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
variable {Λ 𝒜 G B : Type} [CommRing Λ] [CommRing 𝒜] [Algebra Λ 𝒜] [Algebra Λ K] {s g ρ : ℕ}

variable (K) in
abbrev auxDef_74 : 𝒜 →ₐ[Λ] K ⊗[Λ] 𝒜 := Algebra.TensorProduct.includeRight

theorem alg_hom_aeval_eq_of_mvpoly_lem_3 {ν : Type} (y : ν → 𝒜) (P : MvPolynomial ν Λ) :
    eval₂ ((algebraMap K (K ⊗[Λ] 𝒜)).comp (algebraMap Λ K)) (fun i => auxDef_74 (Λ := Λ) K (y i)) P = auxDef_74 K (aeval y P) := by
  rw [comp_aeval_apply, aeval_def]
  congr 1

theorem alg_hom_aeval_eq_of_mvpoly_lem_19 {ν : Type} (y : ν → 𝒜) (P : MvPolynomial ν Λ) :
    aeval (fun i => auxDef_74 (Λ := Λ) K (y i)) (P.map (algebraMap Λ K)) = auxDef_74 K (aeval y P) := by
  rw [aeval_def, eval₂_map, alg_hom_aeval_eq_of_mvpoly_lem_3]

theorem aeval_eq_of_witt_mvpoly_lem_3 (σ : Λ →+* WittVector p K) (hσ : ∀ c, algebraMap Λ K c = (σ c).coeff 0) {ν : Type}
    (y : ν → 𝒜) (P : MvPolynomial ν Λ) :
    aux_sym_8264 p K (fun i => auxDef_74 (Λ := Λ) K (y i)) (P.map σ) = auxDef_74 K (aeval y P) := by
  rw [aux_sym_8264, eval₂_map, ← alg_hom_aeval_eq_of_mvpoly_lem_3]
  congr 1
  exact RingHom.ext fun c => by
    show algebraMap K (K ⊗[Λ] 𝒜) ((σ c).coeff 0) = algebraMap K (K ⊗[Λ] 𝒜) (algebraMap Λ K c)
    rw [hσ]

theorem option_lem_10 (M : AuxNs6115 Λ 𝒜 s g ρ G B) (β : B) :
    (fun o : Option (Fin s) => o.elim (auxDef_74 (Λ := Λ) K (M.gen (M.fr (M.par β) (M.pos β))))
      fun i => auxDef_74 (Λ := Λ) K (M.gen (M.fr β i))) =
      fun o => auxDef_74 (Λ := Λ) K (M.gen (o.elim (M.fr (M.par β) (M.pos β)) (M.fr β))) := by
  funext o
  cases o <;> rfl

def wittMvpolyRingHomDef_5 (M : AuxNs6115 Λ 𝒜 s g ρ G B) (σ : Λ →+* WittVector p K) (hσ : ∀ c, algebraMap Λ K c = (σ c).coeff 0)
    {H : ℕ} (Φ : AuxNs6552 K (K ⊗[Λ] 𝒜) s H) (hgen : ∀ x, auxDef_74 K (M.gen x) ∈ Φ.F 1) : AuxNs150 p K Φ g B where
  ξ β i := auxDef_74 K (M.gen (M.fr β i))
  aux_sym_444 β i := auxDef_74 K (M.gen (M.fr' β i))
  inv β i := ⟨by rw [← map_mul, M.inv, map_one], hgen _, hgen _⟩
  root := M.root
  par := M.par
  rk := M.rk
  aux_sym_8621 := M.aux_sym_8621
  aux_sym_10494 := M.aux_sym_10494
  pos := M.pos
  E β h :=
    { i₀ := M.pos β
      P := (M.P β).map σ
      u := auxDef_74 K (M.gen (M.u β))
      u' := auxDef_74 K (M.gen (M.u' β))
      deg := (mvpoly_le_of_ring_hom_lem_4 _ _).trans_lt (M.deg β)
      mem := ⟨hgen _, fun _ => hgen _, hgen _, hgen _⟩
      zero := by rw [option_lem_10, aeval_eq_of_witt_mvpoly_lem_3 σ hσ, (M.rel β h).1, map_zero]
      hu := by rw [option_lem_10, pderiv_map, aeval_eq_of_witt_mvpoly_lem_3 σ hσ, ← map_mul, (M.rel β h).2.1, map_one]
      hu' := by rw [option_lem_10, pderiv_map, aeval_eq_of_witt_mvpoly_lem_3 σ hσ, ← map_mul, (M.rel β h).2.2, map_one] }
  step β h := ⟨(M.step β h).1, rfl, fun i hi => by simp only [(M.step β h).2 i hi]⟩
  jac β := auxDef_74 K (M.jac β)
  aux_sym_1200 := by rw [M.aux_sym_1200, map_one]
  aux_sym_3320 β h := by
    have key : M.jac β = M.jac (M.par β) * -(M.gen (M.u β) *
        aeval (fun o : Option (Fin s) => M.gen (o.elim (M.fr (M.par β) (M.pos β)) (M.fr β)))
          (pderiv (some (M.pos β)) (M.P β))) := by
      linear_combination (-M.jac β) * (M.rel β h).2.2 +
        aeval (fun o : Option (Fin s) => M.gen (o.elim (M.fr (M.par β) (M.pos β)) (M.fr β)))
          (pderiv (some (M.pos β)) (M.P β)) * M.aux_sym_3320 β h
    show auxDef_74 K (M.jac β) = auxDef_74 K (M.jac (M.par β)) * -(auxDef_74 K (M.gen (M.u β)) *
      aux_sym_8264 p K (fun o : Option (Fin s) => o.elim (auxDef_74 K (M.gen (M.fr (M.par β) (M.pos β))))
        fun i => auxDef_74 K (M.gen (M.fr β i))) (pderiv (some (M.pos β)) ((M.P β).map σ)))
    rw [option_lem_10, pderiv_map, aeval_eq_of_witt_mvpoly_lem_3 σ hσ, key, map_mul, map_neg, map_mul]

theorem alg_hom_eq_lem_339 (S : Type) [CommRing S] [Algebra K S] [Algebra Λ S] [IsScalarTower Λ K S]
    (φ : 𝒜 →ₐ[Λ] S) (a : 𝒜) : AlgHom.liftEquiv Λ K 𝒜 S φ (auxDef_74 K a) = φ a := by
  show AlgHom.liftEquiv Λ K 𝒜 S φ ((1 : K) ⊗ₜ[Λ] a) = φ a
  rw [AlgHom.liftEquiv_tmul, one_smul]

def wittRingHomAlgHomDef_5 (σ : Λ →+* WittVector p K) (hσ : ∀ c, algebraMap Λ K c = (σ c).coeff 0) (S : Type)
    [CommRing S] [Algebra K S] [Algebra Λ S] [IsScalarTower Λ K S] (m : ℕ)
    (χ : 𝒜 →+* TruncatedWittVector p (m + 1) S)
    (hχ : ∀ c, χ (algebraMap Λ 𝒜 c) = WittVector.truncate (m + 1) (WittVector.map (algebraMap K S) (σ c))) :
    𝒜 →ₐ[Λ] S :=
  { (aux_decl_236 p S m).comp χ with
    commutes' := fun c => by
      show aux_decl_236 p S m (χ (algebraMap Λ 𝒜 c)) = algebraMap Λ S c
      rw [hχ, IsScalarTower.algebraMap_apply Λ K S, hσ]
      exact (witt_coeff_eq_lem_4 _).trans (WittVector.map_coeff _ _ _) }

def auxDef_6660 (M : AuxNs6115 Λ 𝒜 s g ρ G B) (σ : Λ →+* WittVector p K) (hσ : ∀ c, algebraMap Λ K c = (σ c).coeff 0)
    {H : ℕ} (Φ : AuxNs6552 K (K ⊗[Λ] 𝒜) s H) (hgen : ∀ x, auxDef_74 K (M.gen x) ∈ Φ.F 1) (m : ℕ) (S : Type) [CommRing S]
    [Algebra K S] [Algebra Λ S] [IsScalarTower Λ K S] (χ : 𝒜 →+* TruncatedWittVector p (m + 1) S)
    (hχ : ∀ c, χ (algebraMap Λ 𝒜 c) = WittVector.truncate (m + 1) (WittVector.map (algebraMap K S) (σ c))) :
    (wittMvpolyRingHomDef_5 M σ hσ Φ hgen).aux_sym_3628 p K m S where
  f := AlgHom.liftEquiv Λ K 𝒜 S (wittRingHomAlgHomDef_5 σ hσ S m χ hχ)
  x β i := (χ (M.gen (M.fr β i))).out
  aux_sym_5807 β i := by
    rw [coeff_eq_lem_52]
    exact (alg_hom_eq_lem_339 (K := K) S (wittRingHomAlgHomDef_5 σ hσ S m χ hχ) (M.gen (M.fr β i))).symm
  aux_sym_1626 β hβ i hi j _ := by
    show (χ (M.gen (M.fr (M.par β) i))).out.coeff j = (χ (M.gen (M.fr β i))).out.coeff j
    rw [(M.step β hβ).2 i hi]
  rel β h j hj := by
    have h2 : (⇑(WittVector.truncate (m + 1)) ∘ fun o : Option (Fin s) =>
        o.elim ((χ (M.gen (M.fr (M.par β) (M.pos β)))).out) fun i => (χ (M.gen (M.fr β i))).out) =
        ⇑χ ∘ fun o => M.gen (o.elim (M.fr (M.par β) (M.pos β)) (M.fr β)) := by
      funext o
      cases o <;> exact witt_eq_lem_37 _
    have h1 : (WittVector.truncate (m + 1)).comp ((aux_sym_6310.aux_sym_2745 p K S).comp σ) = χ.comp (algebraMap Λ 𝒜) :=
      RingHom.ext fun c => (hχ c).symm
    have ht : WittVector.truncate (m + 1) (aux_sym_1036 p K (fun o : Option (Fin s) =>
        o.elim ((χ (M.gen (M.fr (M.par β) (M.pos β)))).out) fun i => (χ (M.gen (M.fr β i))).out)
        ((M.P β).map σ)) = 0 := by
      rw [aux_sym_1036, eval₂_map, eval₂_comp_left, h1, h2, ← eval₂_comp_left, ← aeval_def, (M.rel β h).1, map_zero]
    have := congrArg (TruncatedWittVector.coeff ⟨j, Nat.lt_succ_of_le hj⟩) ht
    rw [WittVector.coeff_truncate, TruncatedWittVector.coeff_zero] at this
    exact this

theorem of_witt_ring_hom_lem_2 (M : AuxNs6115 Λ 𝒜 s g ρ G B) (σ : Λ →+* WittVector p K)
    (hσ : ∀ c, algebraMap Λ K c = (σ c).coeff 0) {H : ℕ} (Φ : AuxNs6552 K (K ⊗[Λ] 𝒜) s H)
    (hΦ : ∀ D, Φ.F D = (restrictTotalDegree G K D).map (aeval fun x => auxDef_74 K (M.gen x)).toLinearMap)
    (hgen : ∀ x, auxDef_74 K (M.gen x) ∈ Φ.F 1) {l m D κ κ' : ℕ} (Q : AuxStruct4 K fun _ : Fin s => m + 1)
    (q : aux_sym_7179 (K ⊗[Λ] 𝒜) s m) (β : B) {e : Fin s → ℤ} {ε N : ℕ}
    (hQ : ∀ (A : Type) [CommRing A] [Algebra K A] (z : (wittMvpolyRingHomDef_5 M σ hσ Φ hgen).aux_sym_3628 p K m A),
      aux_sym_4249.AuxNs4096.aux_sym_9450.ev K _ (z.x (wittMvpolyRingHomDef_5 M σ hσ Φ hgen).root) Q =
        z.f ((wittMvpolyRingHomDef_5 M σ hσ Φ hgen).jac β * ∏ i, (wittMvpolyRingHomDef_5 M σ hσ Φ hgen).ξ β i) ^ (l * p ^ m) *
          eval₂ z.f.toRingHom (fun v => (z.x β v.1).coeff (v.2 + 1) *
            z.f ((wittMvpolyRingHomDef_5 M σ hσ Φ hgen).aux_sym_444 β v.1) ^ p ^ (v.2 + 1 : ℕ)) q)
    (hCF : wittMvpolySubmoduleDef_23 p K (Φ.F D) κ q e ε N) (hκ : κ ≤ κ') : M.auxDef_8931 p K σ l m D κ' Q β e ε N := by
  obtain ⟨aux_sym_4259, h_step_44942, h_step_38055, h_step_18203⟩ := hCF
  obtain ⟨R', h_step_51603, h_step_34677, h_step_34919⟩ := alg_hom_eq_of_coeff_lem (fun x => auxDef_74 K (M.gen x)) D κ (aux_sym_1565 p) aux_sym_4259
    (fun a => hΦ D ▸ h_step_44942 a) h_step_38055
  refine ⟨R', h_step_51603, h_step_34677.mono hκ, ?_⟩
  intro S _ _ χ u u' t hχ hu ht hx
  letI : Algebra Λ S := ((algebraMap K S).comp (algebraMap Λ K)).toAlgebra
  haveI : IsScalarTower Λ K S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let z := auxDef_6660 M σ hσ Φ hgen m S χ hχ
  have hf : ∀ a, z.f (auxDef_74 K a) = (χ a).coeff 0 := fun a =>
    alg_hom_eq_lem_339 (K := K) S (wittRingHomAlgHomDef_5 σ hσ S m χ hχ) a
  have hinv : ∀ i, ((χ (M.gen (M.fr β i))).out).coeff 0 * z.f (auxDef_74 K (M.gen (M.fr' β i))) = 1 := fun i => by
    rw [coeff_eq_lem_52, hf]
    show aux_decl_236 p S m (χ _) * aux_decl_236 p S m (χ _) = 1
    rw [← map_mul, ← map_mul, M.inv, map_one, map_one]
  have hxj : ∀ i, ∀ j ≤ m, ((χ (M.gen (M.fr β i))).out * u ^ (-e i).toNat).coeff j =
      (u ^ (e i).toNat * u' i).coeff j := fun i j hj => by
    have h := congrArg (TruncatedWittVector.coeff ⟨j, Nat.lt_succ_of_le hj⟩)
      (show WittVector.truncate (m + 1) ((χ (M.gen (M.fr β i))).out * u ^ (-e i).toNat) =
        WittVector.truncate (m + 1) (u ^ (e i).toNat * u' i) by rw [map_mul, map_pow, witt_eq_lem_37, hx i])
    rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at h
  have h_step_206 := h_step_18203 S z.f (fun i => (χ (M.gen (M.fr β i))).out) u' u
    (fun i => z.f (auxDef_74 K (M.gen (M.fr' β i)))) t hinv hu ht hxj
  have h_step_22666 : z.f ((wittMvpolyRingHomDef_5 M σ hσ Φ hgen).jac β * ∏ i, (wittMvpolyRingHomDef_5 M σ hσ Φ hgen).ξ β i) = (χ (M.aux_decl_26 β)).coeff 0 := by
    rw [← hf]
    show z.f (auxDef_74 K (M.jac β) * ∏ i, auxDef_74 K (M.gen (M.fr β i))) = z.f (auxDef_74 K (M.jac β * ∏ i, M.gen (M.fr β i)))
    rw [map_mul (auxDef_74 K), map_prod]
  have h_step_28206 : aux_sym_4249.AuxNs4096.aux_sym_9450.ev K _ (fun i => (χ (M.gen (M.fr M.root i))).out) Q =
      (χ (M.aux_decl_26 β)).coeff 0 ^ (l * p ^ m) * eval₂ z.f.toRingHom (fun v => ((χ (M.gen (M.fr β v.1))).out).coeff (v.2 + 1) *
        z.f (auxDef_74 K (M.gen (M.fr' β v.1))) ^ p ^ (v.2 + 1 : ℕ)) q := by
    rw [← h_step_22666]
    exact hQ S z
  have hG : (fun a => (χ (M.gen a)).coeff 0) = fun a => z.f (auxDef_74 K (M.gen a)) := funext fun a => (hf _).symm
  rw [h_step_28206, hG, h_step_34919 S z.f (wittCoeffDef_9 p u u' t), ← h_step_206]
  ring

end frames

theorem _root_.aux_sym_5167.aux_sym_10678.AuxNs5246.prime_lem_4 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], auxDef_2706 p K := by
  intro p _ K _ _ h_step_32164 h_step_49823 h_step_51983 h_step_47953 h_step_12437 Λ 𝒜 G B _ _ _ _ _ s g ρ l c' M σ hs hl hc'
  letI : Algebra Λ K := ((WittVector.constantCoeff (p := p) (R := K)).comp σ).toAlgebra
  have hσ : ∀ c, algebraMap Λ K c = (σ c).coeff 0 := fun _ => rfl
  have hg : 0 < g := Nat.lt_of_le_of_lt (Nat.zero_le _) (M.deg M.root)
  obtain ⟨Φ, hΦ⟩ := h_step_12437 s g ρ (K ⊗[Λ] 𝒜) G (fun i => auxDef_74 K (M.gen (M.fr M.root i))) (fun x => auxDef_74 K (M.gen x))
    (M.δ.map (algebraMap Λ K)) (fun a => auxDef_74 K (M.ω a)) (by rw [M.fld_2087, map_one])
    (by rw [alg_hom_aeval_eq_of_mvpoly_lem_19]; exact M.mvpoly_aeval_fld.1.map _)
    ((mvpoly_le_of_ring_hom_lem_4 _ _).trans M.mvpoly_aeval_fld.2) hg (fun x a => by
      obtain ⟨μ, hμ, heq⟩ := M.table x a
      refine ⟨fun b => (μ b).map (algebraMap Λ K),
        fun b => (mvpoly_le_of_ring_hom_lem_4 _ _).trans (hμ b), ?_⟩
      simp only [alg_hom_aeval_eq_of_mvpoly_lem_19]
      rw [← map_mul, ← map_mul, heq, map_sum]
      simp only [map_mul])
  have hgen : ∀ x, auxDef_74 K (M.gen x) ∈ Φ.F 1 := fun x => by
    rw [hΦ]
    exact ⟨X x, (mem_restrictTotalDegree _ _ _).2 (by rw [totalDegree_X]), by simp⟩
  obtain ⟨Q, q, h_step_17208, h_step_21559, hq, aux_sym_398⟩ := h_step_32164 s g ((ρ + 1) * g ^ s) l c' B (K ⊗[Λ] 𝒜) Φ (wittMvpolyRingHomDef_5 M σ hσ Φ hgen) hs hg
    (by positivity) hl hc'
  refine ⟨Q, h_step_17208, h_step_21559, fun β => ?_⟩
  obtain ⟨hqc, hqW, h_step_45902⟩ := hq β
  have h_step_33668 := fun (A : Type) [CommRing A] [Algebra K A] (z : (wittMvpolyRingHomDef_5 M σ hσ Φ hgen).aux_sym_3628 p K (2 ^ l) A) => aux_sym_398 A z β
  refine ⟨of_witt_ring_hom_lem_2 M σ hσ Φ hΦ hgen Q (q β) β h_step_33668 (h_step_49823 _ s _ _ _ (q β) hqc hqW) ?_,
    fun e he => ?_, fun e => of_witt_ring_hom_lem_2 M σ hσ Φ hΦ hgen Q (q β) β h_step_33668
      (h_step_47953 _ s _ _ _ (q β) hqc hqW e) ?_⟩
  · nlinarith [Nat.zero_le ((2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l)]
  · obtain ⟨i₀, hi₀⟩ := he
    have h := h_step_51983 _ s _ _ _ (q β) hqc hqW e i₀ _ hi₀ (h_step_45902 e i₀)
    have aux_sym_2099 : ∀ a b c : ℕ, min (a * c) (b * c) = min a b * c := fun a b c => by
      rcases le_total a b with hab | hab
      · rw [min_eq_left hab, min_eq_left (Nat.mul_le_mul_right c hab)]
      · rw [min_eq_right hab, min_eq_right (Nat.mul_le_mul_right c hab)]
    rw [aux_sym_2099] at h
    exact of_witt_ring_hom_lem_2 M σ hσ Φ hΦ hgen Q (q β) β h_step_33668 h (le_of_eq (by ring))
  · nlinarith [Nat.zero_le ((2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l)]

end aux_sym_5167.aux_sym_10678.AuxNs5246.WittMvpolyNs2
