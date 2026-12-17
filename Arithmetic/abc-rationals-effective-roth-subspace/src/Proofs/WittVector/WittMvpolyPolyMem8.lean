import Proofs.WittVector.WittNumberFieldPlaceDefs4
import Proofs.WittVector.WittPolyPrime2

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs896.AuxNs4816
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

section Degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

theorem aux_mem_lem_262 {x y : ℝ} (h : x ≤ y) {Q : AuxStruct4 K dep} (hQ : Q ∈ submoduleDef_45 p dep K 1 x) :
    Q ∈ submoduleDef_45 p dep K 1 y :=
  aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hQ a ha).trans h

theorem aux_mem_lem_2473 (r : K) : (C r : AuxStruct4 K dep) ∈ submoduleDef_45 p dep K 1 0 :=
  aux_sym_6919.2 fun a ha => by
    rw [C_apply] at ha
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
    simp [aux_sym_377]

theorem aux_mem_lem_2416 : (1 : AuxStruct4 K dep) ∈ submoduleDef_45 p dep K 1 0 := by
  simpa using aux_mem_lem_2473 (p := p) (dep := dep) (1 : K)

theorem aux_mem_lem_2330 (v : aux_sym_384 dep) : (X v : AuxStruct4 K dep) ∈ submoduleDef_45 p dep K 1 (aux_sym_3308 p v) :=
  aux_sym_6919.2 fun a ha => by
    have e : (X v : AuxStruct4 K dep) = monomial (Finsupp.single v 1) 1 := rfl
    rw [e] at ha
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
    simp [aux_sym_377, Finsupp.weight_apply]

theorem sum_prod_mem_of_finset_lem_17 {κ : Type} (s : Finset κ) (x : κ → AuxStruct4 K dep) (e : κ → ℕ) (w : κ → ℝ)
    (h : ∀ i ∈ s, x i ∈ submoduleDef_45 p dep K 1 (w i)) :
    ∏ i ∈ s, x i ^ e i ∈ submoduleDef_45 p dep K 1 (∑ i ∈ s, (e i : ℝ) * w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_mem_lem_2416 (p := p) (dep := dep) (K := K)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact aux_sym_3570 (aux_mem_lem_1507 (h i (Finset.mem_insert_self i s)) (e i))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem aeval_mem_lem_6 {ι' : Type} {h_step_5712 : ι' → ℕ} (x : aux_sym_384 dep → AuxStruct4 K h_step_5712)
    (hx : ∀ v, x v ∈ submoduleDef_45 p h_step_5712 K 1 (aux_sym_3308 p v)) {β : ℝ} {Q : AuxStruct4 K dep} (hQ : Q ∈ submoduleDef_45 p dep K 1 β) :
    aeval x Q ∈ submoduleDef_45 p h_step_5712 K 1 β := by
  classical
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [aeval_monomial, algebraMap_eq]
  have h1 := aux_sym_3570 (aux_mem_lem_2473 (p := p) (dep := h_step_5712) (Q.coeff a))
    (sum_prod_mem_of_finset_lem_17 a.support x (fun v => a v) (fun v => aux_sym_3308 p v) fun v _ => hx v)
  refine aux_mem_lem_262 ?_ h1
  have h2 := aux_sym_6919.1 hQ a ha
  simpa [aux_sym_377, Finsupp.weight_apply, Finsupp.sum] using h2

theorem mvpoly_eval_mem_lem {σ : Type} (P : MvPolynomial σ ℤ) (x : σ → AuxStruct4 K dep) {w : ℝ} (hw : 0 ≤ w)
    (hx : ∀ i, x i ∈ submoduleDef_45 p dep K 1 w) : eval₂ (Int.castRingHom _) x P ∈ submoduleDef_45 p dep K 1
        (P.totalDegree * w) := by
  classical
  rw [eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hc : (Int.castRingHom (AuxStruct4 K dep) (P.coeff a)) = C ((P.coeff a : ℤ) : K) := by simp
  rw [hc]
  have h1 := aux_sym_3570 (aux_mem_lem_2473 (p := p) (dep := dep) ((P.coeff a : ℤ) : K))
    (sum_prod_mem_of_finset_lem_17 a.support x (fun i => a i) (fun _ => w) fun i _ => hx i)
  refine aux_mem_lem_262 ?_ h1
  rw [zero_add, ← Finset.sum_mul]
  have h2 := le_totalDegree ha
  have h3 : (∑ i ∈ a.support, (a i : ℝ)) ≤ P.totalDegree := by
    exact_mod_cast (show (∑ i ∈ a.support, a i) ≤ P.totalDegree from h2)
  exact mul_le_mul_of_nonneg_right h3 hw

theorem coeff_mem_of_poly_lem_14 {c c' : ℝ} {f g : Polynomial (AuxStruct4 K dep)}
    (hf : ∀ k, f.coeff k ∈ submoduleDef_45 p dep K 1 c) (hg : ∀ k, g.coeff k ∈ submoduleDef_45 p dep K 1 c') :
    ∀ k, (f * g).coeff k ∈ submoduleDef_45 p dep K 1 (c + c') := fun k => by
  rw [Polynomial.coeff_mul]
  exact Submodule.sum_mem _ fun x _ => aux_sym_3570 (hf _) (hg _)

theorem card_coeff_mem_of_poly_lem {κ : Type} (s : Finset κ) (f : κ → Polynomial (AuxStruct4 K dep)) {c : ℝ}
    (hf : ∀ i ∈ s, ∀ k, (f i).coeff k ∈ submoduleDef_45 p dep K 1 c) :
    ∀ k, (∏ i ∈ s, f i).coeff k ∈ submoduleDef_45 p dep K 1 (s.card * c) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k
    rw [Finset.prod_empty, Polynomial.coeff_one, Finset.card_empty, Nat.cast_zero, zero_mul]
    split_ifs
    · exact aux_mem_lem_2416
    · exact Submodule.zero_mem _
  | insert i s hi ih =>
    intro k
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    refine aux_mem_lem_262 (le_of_eq (by push_cast; ring)) (coeff_mem_of_poly_lem_14 (hf i
        (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)) k)

theorem det_coeff_mem_of_poly_lem {m : ℕ} (A : Matrix (Fin m) (Fin m) (Polynomial (AuxStruct4 K dep))) {c : ℝ}
    (hA : ∀ i j k, (A i j).coeff k ∈ submoduleDef_45 p dep K 1 c) : ∀ k, A.det.coeff k ∈ submoduleDef_45 p dep K 1 (m * c)
        := fun k => by
  rw [Matrix.det_apply, Polynomial.finsetSum_coeff]
  refine Submodule.sum_mem _ fun σ _ => ?_
  have h := card_coeff_mem_of_poly_lem Finset.univ (fun i => A (σ i) i) (fun i _ => hA _ _) k
  rw [Finset.card_univ, Fintype.card_fin] at h
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rwa [hs, one_smul]
  · rw [hs, Units.neg_smul, one_smul, Polynomial.coeff_neg]
    exact Submodule.neg_mem _ h

theorem coeff_mem_of_matrix_lem {m : ℕ} (M : Matrix (Fin m) (Fin m) (AuxStruct4 K dep)) {c : ℝ} (hc : 0 ≤ c)
    (hM : ∀ i j, M i j ∈ submoduleDef_45 p dep K 1 c) : ∀ k, M.charpoly.coeff k ∈ submoduleDef_45 p dep K 1 (m * c) :=
  det_coeff_mem_of_poly_lem M.charmatrix fun i j k => by
    rw [Matrix.charmatrix_apply, Polynomial.coeff_sub, Matrix.diagonal_apply, Polynomial.coeff_C]
    refine Submodule.sub_mem _ ?_ ?_
    · split_ifs
      · rw [Polynomial.coeff_X]
        split_ifs
        · exact aux_mem_lem_262 hc aux_mem_lem_2416
        · exact Submodule.zero_mem _
      · rw [Polynomial.coeff_zero]
        exact Submodule.zero_mem _
    · split_ifs
      · exact hM i j
      · exact Submodule.zero_mem _

end Degrees

def auxDef_8925 {ι : Type} {n : ℕ} (hn : 0 < n) (i : ι) : aux_sym_384 fun _ : ι => n := ⟨(i, 0), hn⟩

def auxDef_13815 {ι ι' : Type} {n : ℕ} (f : ι → ι') (u : aux_sym_384 fun _ : ι => n) : aux_sym_384 fun _ : ι' => n :=
  ⟨(f u.1.1, u.1.2), u.2⟩

theorem aux_eq_lem_6738 {p : ℕ} {ι : Type} {n : ℕ} (hn : 0 < n) (i : ι) :
    aux_sym_3308 p (auxDef_8925 hn i) = (p : ℝ) / (p : ℝ) ^ n := by
  simp [aux_sym_3308, auxDef_8925]

theorem aux_eq_lem_14321 {p : ℕ} {ι ι' : Type} {n : ℕ} (f : ι → ι') (u : aux_sym_384 fun _ : ι => n) :
    aux_sym_3308 p (auxDef_13815 f u) = aux_sym_3308 p u := by
  simp [aux_sym_3308, auxDef_13815]

theorem poly_matrix_eq_lem {S : Type} [CommRing S] {d : ℕ} (m : Matrix (Fin d) (Fin d) S) (w : Fin d → S)
    (x : S)
    (h : m.mulVec w = x • w) (f : Polynomial S) : (Polynomial.aeval m f).mulVec w = f.eval x • w :=
        by
  induction f using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec,
      Polynomial.eval_C]
  | add f g hf hg => rw [map_add, Matrix.add_mulVec, hf, hg, Polynomial.eval_add, add_smul]
  | monomial k a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X, ← Matrix.mulVec_mulVec, h,
        Matrix.mulVec_smul, ih,
      smul_smul]
    congr 1
    simp only [Polynomial.eval_mul, Polynomial.eval_X]
    ring

section Points
variable {γ Φ B : Type} {s : ℕ} (𝓜 : aux_sym_8528.AuxNs6735 γ s Φ B)

theorem coeff_of_mvpoly_lem_3 {p : ℕ} [Fact p.Prime] {ι S : Type} [CommRing S] (c : γ → WittVector p S)
    (x : ι → WittVector p S) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    (aux_sym_416 c x P).coeff 0 =
      eval₂ (Int.castRingHom S) (Sum.elim (fun g => (c g).coeff 0) fun i => (x i).coeff 0) P := by
  have h : (WittVector.constantCoeff (p := p) (R := S)).comp (aux_sym_416 c x) =
      eval₂Hom (Int.castRingHom S) (Sum.elim (fun g => (c g).coeff 0) fun i => (x i).coeff 0) := by
    rw [aux_sym_416, MvPolynomial.comp_eval₂Hom]
    congr 1
    · exact RingHom.ext_int _ _
    · funext y
      cases y <;> rfl
  exact DFunLike.congr_fun h P

theorem eq_of_mvpoly_ring_hom_lem_40 {ι S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (c : γ → S) (x : ι
    → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : aux_sym_416
        (fun g => f (c g)) (fun i => f (x i)) P = f (aux_sym_416 c x
        P) := by
  rw [aux_sym_416, aux_sym_416, coe_eval₂Hom, coe_eval₂Hom, eval₂_comp_left]
  congr 1
  · exact RingHom.ext_int _ _
  · funext y
    cases y <;> rfl

theorem eq_of_mvpoly_poly_lem_55 {ι S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (c : γ → S) (x :
    ι → S)
    (Θ : S) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    mvpolyPolyEvalDef_8
        (fun g => f (c g)) (fun i => f (x i)) (f Θ) a = f (mvpolyPolyEvalDef_8 c x Θ a) := by
  rw [mvpolyPolyEvalDef_8, mvpolyPolyEvalDef_8, Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext (eq_of_mvpoly_ring_hom_lem_40 f c x)

theorem of_mvpoly_ideal_lem_25 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R')
    {I : Ideal (MvPolynomial γ ℤ)} {c : γ → R} (h : mvpolyIdealAevalDef_2 I c) : mvpolyIdealAevalDef_2 I
        fun g => f (c g)
        := fun P hP => by
  have h0 := congrArg f (h P hP)
  rw [map_zero, aeval_def, eval₂_comp_left] at h0
  rw [aeval_def, ← h0]
  congr 1
  exact RingHom.ext_int _ _

theorem of_ring_hom_lem_159 {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') {c : γ → S}
    {T : Fin s → S} {Θ : S} {v : Φ → S} (h : AuxNs6637.auxDef_4822 𝓜 c T Θ v) :
    AuxNs6637.auxDef_4822 𝓜
        (fun g => f (c g)) (fun i => f (T i)) (f Θ) (fun g => f (v g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by rw [eq_of_mvpoly_ring_hom_lem_40]; exact h1.map f, by rw [eq_of_mvpoly_poly_lem_55, h2, map_zero],
    fun g => by rw [eq_of_mvpoly_ring_hom_lem_40, eq_of_mvpoly_poly_lem_55, ← map_mul, h3]⟩

variable (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 0 < n) (c : γ → WittVector p (aux_sym_7932 p))

def aux_decl_236 : MvPolynomial (γ ⊕ Fin s) ℤ →+* AuxStruct4 (aux_sym_7932 p) fun _ : Fin s => n :=
  eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C ((c g).coeff 0)) fun i => X (auxDef_8925 hn
      i))

variable {p n hn c}

theorem coeff_of_mvpoly_lem_26 {S : Type} [CommRing S] [Algebra (aux_sym_7932 p) S] (T : aux_sym_3628 p (Fin s) S)
    (P : MvPolynomial (γ ⊕ Fin s) ℤ) :
    ev (aux_sym_7932 p) (fun _ : Fin s => n) T (aux_decl_236 p n hn c P) =
      (aux_sym_416 (fun g => WittVector.map (algebraMap (aux_sym_7932 p) S) (c g)) T P).coeff 0 := by
  rw [coeff_of_mvpoly_lem_3]
  have h : (ev (aux_sym_7932 p) (fun _ : Fin s => n) T).toRingHom.comp (aux_decl_236 p n hn c) =
      eval₂Hom (Int.castRingHom S) (Sum.elim
        (fun g => (WittVector.map (algebraMap (aux_sym_7932 p) S) (c g)).coeff 0) fun i => (T i).coeff 0) :=
            by
    rw [aux_decl_236, MvPolynomial.comp_eval₂Hom]
    congr 1
    · exact RingHom.ext_int _ _
    · funext y
      cases y with
      | inl g =>
        simp only [Sum.elim_inl, WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      | inr i =>
        simp only [Sum.elim_inr, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        exact aux_lem_23598 T _
  exact DFunLike.congr_fun h P

theorem witt_alg_hom_lem_3 {S : Type} [CommRing S] [Algebra (aux_sym_7932 p) S] (T : aux_sym_3628 p (Fin s) S)
    (Θ : WittVector p S) :
    ((𝓜.W.map (aux_decl_236 p n hn c)).map (ev (aux_sym_7932 p) (fun _ : Fin s => n) T).toRingHom).eval
        (Θ.coeff 0) =
      (mvpolyPolyEvalDef_8
          (fun g => WittVector.map (algebraMap (aux_sym_7932 p) S) (c g)) T Θ 𝓜.W).coeff 0 := by
  have h : (ev (aux_sym_7932 p) (fun _ : Fin s => n) T).toRingHom.comp (aux_decl_236 p n hn c) =
      (WittVector.constantCoeff (p := p)).comp
        (aux_sym_416 (fun g => WittVector.map (algebraMap (aux_sym_7932 p) S) (c g)) T) :=
    RingHom.ext fun P => by
      rw [RingHom.comp_apply, RingHom.comp_apply, WittVector.constantCoeff_apply]
      exact coeff_of_mvpoly_lem_26 T P
  rw [Polynomial.map_map, h, Polynomial.eval_map, mvpolyPolyEvalDef_8, ←
      WittVector.constantCoeff_apply,
    ← Polynomial.hom_eval₂, WittVector.constantCoeff_apply]

end Points

section Universal
variable {γ Φ B : Type} {s : ℕ} (𝓜 : aux_sym_8528.AuxNs6735 γ s Φ B) {p : ℕ} [Fact p.Prime] {n : ℕ}
    (hn : 0 < n)
  (c : γ → WittVector p (aux_sym_7932 p))

def aux_sym_7275 : Polynomial (Localization.Away (aux_decl_236 p n hn c 𝓜.dl)) :=
  (𝓜.W.map (aux_decl_236 p n hn c)).map (algebraMap _ _)

theorem poly_lem_104 : (aux_sym_7275 𝓜 hn c).Monic :=
  (𝓜.monic.1.map _).map _

theorem witt_localization_eq_of_mvpoly_lem {I : Ideal (MvPolynomial γ ℤ)} (hM : mvpolyPolyIdealDef_13 𝓜 I) (hc :
    mvpolyIdealAevalDef_2
    I c) :
    ∃ (aux_sym_5961 : aux_sym_3628 p (Fin s) (AdjoinRoot (aux_sym_7275 𝓜 hn c)))
      (h_step_43556 : WittVector p (AdjoinRoot (aux_sym_7275 𝓜 hn c))) (aux_sym_7407 : aux_sym_3628 p Φ (AdjoinRoot
               (aux_sym_7275 𝓜 hn c))),
      AuxNs6637.auxDef_4822 𝓜
          (fun g => WittVector.map (algebraMap (aux_sym_7932 p) _) (c g)) aux_sym_5961 h_step_43556 aux_sym_7407 ∧
      (∀ P, ev (aux_sym_7932 p) (fun _ : Fin s => n) aux_sym_5961 P =
        algebraMap _ _ (algebraMap _ (Localization.Away (aux_decl_236 p n hn c 𝓜.dl)) P)) ∧
      h_step_43556.coeff 0 = AdjoinRoot.root _ := by
  classical
  rcases subsingleton_or_nontrivial (AdjoinRoot (aux_sym_7275 𝓜 hn c)) with hA | hA
  · have : Subsingleton (WittVector p (AdjoinRoot (aux_sym_7275 𝓜 hn c))) :=
      ⟨fun x y => WittVector.ext fun _ => Subsingleton.elim _ _⟩
    exact ⟨0, 0, 0, ⟨isUnit_of_subsingleton _, Subsingleton.elim _ _, fun _ => Subsingleton.elim _
        _⟩,
      fun _ => Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  set A := AdjoinRoot (aux_sym_7275 𝓜 hn c)
  set δ := aux_decl_236 p n hn c 𝓜.dl
  have : CharP A p := charP_of_injective_algebraMap (algebraMap (aux_sym_7932 p) A).injective p
  let ι : (AuxStruct4 (aux_sym_7932 p) fun _ : Fin s => n) →+* A := (algebraMap (Localization.Away δ) A).comp
      (algebraMap _ _)
  let aux_sym_5961 : aux_sym_3628 p (Fin s) A := fun i => WittVector.mk p fun j => if h : j < n then ι (X ⟨(i, j), h⟩)
      else 0
  have h_step_73 : ∀ P, ev (aux_sym_7932 p) (fun _ : Fin s => n) aux_sym_5961 P =
      algebraMap _ A (algebraMap (AuxStruct4 (aux_sym_7932 p) fun _ : Fin s => n) (Localization.Away δ) P) := by
    have h : ev (aux_sym_7932 p) (fun _ : Fin s => n) aux_sym_5961 = (IsScalarTower.toAlgHom (aux_sym_7932 p) (Localization.Away
        δ) A).comp
        (IsScalarTower.toAlgHom (aux_sym_7932 p) (AuxStruct4 (aux_sym_7932 p) fun _ : Fin s => n) (Localization.Away δ)) := by
      refine MvPolynomial.algHom_ext fun x => ?_
      rw [aux_lem_23598]
      simp [aux_sym_5961, ι, x.2]
      rfl
    exact fun P => DFunLike.congr_fun h P
  let cc : WittVector p A →+* A := WittVector.constantCoeff
  let c' : γ → WittVector p A := fun g => WittVector.map (algebraMap (aux_sym_7932 p) A) (c g)
  have hc' : mvpolyIdealAevalDef_2 I c' := of_mvpoly_ideal_lem_25 (WittVector.map (algebraMap (aux_sym_7932 p) A)) hc
  have hc0 : mvpolyIdealAevalDef_2 I fun g => cc (c' g) := of_mvpoly_ideal_lem_25 cc hc'
  set D := aux_sym_416 c' aux_sym_5961 𝓜.dl with hD
  have h_step_32482 : IsUnit (cc D) := by
    have h := coeff_of_mvpoly_lem_26 (hn := hn) (c := c) aux_sym_5961 𝓜.dl
    rw [h_step_73] at h
    rw [show cc D = D.coeff 0 from rfl, ← h]
    exact (IsLocalization.Away.algebraMap_isUnit δ).map _
  let θ : WittVector p A := WittVector.teichmuller p (AdjoinRoot.root _)
  have h_step_54337 : θ.coeff 0 = AdjoinRoot.root _ := WittVector.teichmuller_coeff_zero p _
  have h_step_54229 : cc (mvpolyPolyEvalDef_8 c' aux_sym_5961 θ 𝓜.W) = 0 := by
    have h := witt_alg_hom_lem_3 𝓜 (hn := hn) (c := c) aux_sym_5961 θ
    have aux_sym_398 : (ev (aux_sym_7932 p) (fun _ : Fin s => n) aux_sym_5961).toRingHom =
        (algebraMap (Localization.Away δ) A).comp (algebraMap _ _) := RingHom.ext h_step_73
    rw [aux_sym_398, ← Polynomial.map_map, h_step_54337] at h
    rw [show cc (mvpolyPolyEvalDef_8 c' aux_sym_5961 θ 𝓜.W) = (mvpolyPolyEvalDef_8 c' aux_sym_5961 θ 𝓜.W).coeff 0 from
        rfl, ← h,
        Polynomial.eval_map,
      AdjoinRoot.algebraMap_eq]
    exact AdjoinRoot.eval₂_root (aux_sym_7275 𝓜 hn c)
  have hW' : IsUnit (cc (mvpolyPolyEvalDef_8 c' aux_sym_5961 θ (Polynomial.derivative 𝓜.W))) := by
    obtain ⟨u, hu⟩ := h_step_32482
    have aux_sym_2202 := hM A (fun g => cc (c' g)) (fun i => cc (aux_sym_5961 i)) (cc θ)
      (fun f => mvpolyPolyEvalDef_8 (fun g => cc (c' g)) (fun i => cc (aux_sym_5961 i)) (cc θ)
          (𝓜.el f) * ↑u⁻¹) hc0
      (by rw [eq_of_mvpoly_ring_hom_lem_40, ← hu]; exact u.isUnit) (by rw [eq_of_mvpoly_poly_lem_55, h_step_54229])
      (fun f => by rw [eq_of_mvpoly_ring_hom_lem_40, ← hu, mul_comm, mul_assoc, Units.inv_mul, mul_one])
    rw [← eq_of_mvpoly_poly_lem_55]
    exact aux_sym_2202.1
  let g : Polynomial (WittVector p A) := 𝓜.W.map (aux_sym_416 c' aux_sym_5961)
  obtain ⟨h_step_43556, h_step_32386, h_step_38261⟩ := AuxNs6637.aux_lem_27002 p A 1 g θ one_pos
    (fun j hj => by
      obtain rfl : j = 0 := by omega
      rw [Polynomial.eval_map, WittVector.zero_coeff]
      exact h_step_54229)
    (by rw [Polynomial.derivative_map, Polynomial.eval_map]; exact hW')
  have h_step_52837 : IsUnit (D.coeff 0) := h_step_32482
  obtain ⟨u, hu⟩ := h_step_32482
  have key : cc (D * WittVector.teichmuller p (↑u⁻¹ : A) - 1) = 0 := by
    rw [map_sub, map_mul, map_one]
    change cc D * (WittVector.teichmuller p (↑u⁻¹ : A)).coeff 0 - 1 = 0
    rw [WittVector.teichmuller_coeff_zero, ← hu, Units.mul_inv, sub_self]
  obtain ⟨y, hy, -⟩ := AuxNs6637.aux_lem_27002 p A 1 (Polynomial.C D * Polynomial.X - 1)
    (WittVector.teichmuller p (↑u⁻¹ : A)) one_pos
    (fun j hj => by
      obtain rfl : j = 0 := by omega
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_one, WittVector.zero_coeff]
      exact key)
    (by simpa [Polynomial.derivative_mul] using h_step_52837)
  have h_step_12033 : D * y = 1 := by
    simpa [sub_eq_zero] using hy
  refine ⟨aux_sym_5961, h_step_43556, fun f => y * mvpolyPolyEvalDef_8 c' aux_sym_5961 h_step_43556 (𝓜.el f),
    ⟨⟨⟨D, y, h_step_12033, by rw [mul_comm]; exact h_step_12033⟩, rfl⟩,
      (by rw [mvpolyPolyEvalDef_8, ← Polynomial.eval_map]; exact h_step_32386),
      fun f => by rw [← mul_assoc, h_step_12033, one_mul]⟩, h_step_73, ?_⟩
  rw [h_step_38261 0 one_pos, h_step_54337]

theorem localization_norm_ne_zero_of_witt_lem (hδ : aux_decl_236 p n hn c 𝓜.dl ≠ 0)
    (aux_sym_5961 : aux_sym_3628 p (Fin s) (AdjoinRoot (aux_sym_7275 𝓜 hn c)))
    (h_step_73 : ∀ P, ev (aux_sym_7932 p) (fun _ : Fin s => n) aux_sym_5961 P =
      algebraMap _ _ (algebraMap _ (Localization.Away (aux_decl_236 p n hn c 𝓜.dl)) P))
    (y : AdjoinRoot (aux_sym_7275 𝓜 hn c))
    (hy : ∀ (Ω : Type) [Field Ω] [Algebra (aux_sym_7932 p) Ω] (ψ : AdjoinRoot (aux_sym_7275 𝓜 hn c) →ₐ[aux_sym_7932 p]
        Ω),
      Function.Injective (ev (aux_sym_7932 p) (fun _ : Fin s => n) fun i => WittVector.map (ψ : _ →+* Ω) (aux_sym_5961
          i)) →
        ψ y ≠ 0) :
    Algebra.norm (Localization.Away (aux_decl_236 p n hn c 𝓜.dl)) y ≠ 0 := by
  classical
  have : IsDomain (Localization.Away (aux_decl_236 p n hn c 𝓜.dl)) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hδ)
  have pb := AdjoinRoot.powerBasis' (poly_lem_104 𝓜 hn c)
  have : Module.Free (Localization.Away (aux_decl_236 p n hn c 𝓜.dl)) (AdjoinRoot (aux_sym_7275 𝓜 hn
      c)) := Module.Free.of_basis pb.basis
  have : Module.Finite (Localization.Away (aux_decl_236 p n hn c 𝓜.dl)) (AdjoinRoot (aux_sym_7275 𝓜
      hn c)) := Module.Finite.of_basis pb.basis
  let L := Localization (nonZeroDivisors (Localization.Away (aux_decl_236 p n hn c 𝓜.dl)))
  let aux_sym_10453 := Localization (Algebra.algebraMapSubmonoid (AdjoinRoot (aux_sym_7275 𝓜 hn c))
      (nonZeroDivisors (Localization.Away (aux_decl_236 p n hn c 𝓜.dl))))
  intro hN
  have hL := Algebra.norm_localization (Localization.Away (aux_decl_236 p n hn c 𝓜.dl))
      (nonZeroDivisors (Localization.Away (aux_decl_236 p n hn c 𝓜.dl)))
    (Rₘ := L) (Sₘ := aux_sym_10453) y
  rw [hN, map_zero] at hL
  have h_step_13830 : ¬ IsUnit (algebraMap (AdjoinRoot (aux_sym_7275 𝓜 hn c)) aux_sym_10453 y) := fun hu => by
    have := hu.map (Algebra.norm L)
    rw [hL] at this
    exact not_isUnit_zero this
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (Ideal.span {algebraMap (AdjoinRoot (aux_sym_7275
      𝓜 hn c)) aux_sym_10453 y})
    (by rwa [Ne, Ideal.span_singleton_eq_top])
  let := Ideal.Quotient.field m
  let Ω := AlgebraicClosure (aux_sym_10453 ⧸ m)
  let ψ : AdjoinRoot (aux_sym_7275 𝓜 hn c) →+* Ω := (algebraMap (aux_sym_10453 ⧸ m) Ω).comp
      ((Ideal.Quotient.mk m).comp (algebraMap (AdjoinRoot (aux_sym_7275 𝓜 hn c)) aux_sym_10453))
  have h_step_40989 : ψ y = 0 := by
    change algebraMap (aux_sym_10453 ⧸ m) Ω (Ideal.Quotient.mk m (algebraMap (AdjoinRoot (aux_sym_7275 𝓜 hn
        c)) aux_sym_10453 y)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (hle (Ideal.mem_span_singleton_self _)), map_zero]
  let : Algebra (aux_sym_7932 p) Ω := (ψ.comp (algebraMap (aux_sym_7932 p) (AdjoinRoot (aux_sym_7275 𝓜 hn
      c)))).toAlgebra
  let h_step_17149 : AdjoinRoot (aux_sym_7275 𝓜 hn c) →ₐ[aux_sym_7932 p] Ω := { ψ with commutes' := fun r => rfl }
  have aux_sym_398 : ∀ P, ev (aux_sym_7932 p) (fun _ : Fin s => n) (fun i => WittVector.map ψ (aux_sym_5961 i)) P =
      ψ (algebraMap _ (AdjoinRoot (aux_sym_7275 𝓜 hn c)) (algebraMap _ (Localization.Away
          (aux_decl_236 p n hn c 𝓜.dl)) P)) := fun P => by
    rw [← h_step_73]
    exact (aux_eq_lem_16167 h_step_17149 aux_sym_5961 P).symm
  have hinj : Function.Injective (ev (aux_sym_7932 p) (fun _ : Fin s => n) fun i => WittVector.map ψ (aux_sym_5961 i))
      := by
    have h1 : Function.Injective (algebraMap (AuxStruct4 (aux_sym_7932 p) fun _ : Fin s => n) (Localization.Away
        (aux_decl_236 p n hn c 𝓜.dl))) :=
      IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hδ)
    have h2 : Function.Injective (algebraMap (Localization.Away (aux_decl_236 p n hn c 𝓜.dl)) L) :=
      IsLocalization.injective _ le_rfl
    have h3 : Function.Injective ((algebraMap (aux_sym_10453 ⧸ m) Ω).comp
        ((Ideal.Quotient.mk m).comp (algebraMap L aux_sym_10453))) := RingHom.injective _
    have h4 : ∀ r, ψ (algebraMap _ (AdjoinRoot (aux_sym_7275 𝓜 hn c)) r) = ((algebraMap (aux_sym_10453 ⧸ m)
        Ω).comp
        ((Ideal.Quotient.mk m).comp (algebraMap L aux_sym_10453))) (algebraMap _ L r) := fun r => by
      simp only [ψ, RingHom.comp_apply]
      rw [← IsScalarTower.algebraMap_apply (Localization.Away (aux_decl_236 p n hn c 𝓜.dl))
          (AdjoinRoot (aux_sym_7275 𝓜 hn c)) aux_sym_10453,
        ← IsScalarTower.algebraMap_apply (Localization.Away (aux_decl_236 p n hn c 𝓜.dl)) L aux_sym_10453]
    intro P P' h_step_40482
    rw [aux_sym_398, aux_sym_398, h4, h4] at h_step_40482
    exact h1 (h2 (h3 h_step_40482))
  exact hy Ω h_step_17149 hinj h_step_40989

end Universal

end aux_sym_4781.aux_sym_9190.AuxNs896.AuxNs4816
