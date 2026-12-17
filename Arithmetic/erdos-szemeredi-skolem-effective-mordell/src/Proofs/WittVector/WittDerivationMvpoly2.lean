module
public import Proofs.MvPolynomial.MvpolyMatrixDetDefs2

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167

namespace AuxNs5837

variable {ι : Type}

def auxDef_8925 (l : ι) : aux_sym_384 (fun _ : ι => 2) := ⟨(l, 0), by norm_num⟩

def auxDef_11960 (l : ι) : aux_sym_384 (fun _ : ι => 2) := ⟨(l, 1), by norm_num⟩

def mvpolyAlgHomAevalDef_5 (K : Type) [CommRing K] :
    MvPolynomial ι K →ₐ[K] AuxStruct4 K (fun _ : ι => 2) :=
  aeval fun l => X (auxDef_8925 l)

def aux_decl_626 (K : Type) [CommRing K] :
    MvPolynomial ι (MvPolynomial ι K) →+* AuxStruct4 K (fun _ : ι => 2) :=
  eval₂Hom (mvpolyAlgHomAevalDef_5 K).toRingHom fun l => X (auxDef_11960 l)

def auxDef_12741 (K : Type) [CommRing K] (m : ι →₀ ℕ) : AuxStruct4 K (fun _ : ι => 2) :=
  m.prod fun l e => X (auxDef_11960 l) ^ e

variable (p : ℕ) [Fact p.Prime]

theorem mvpoly_le_of_ring_hom_lem_4 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (q : MvPolynomial ι R) : (map f q).totalDegree ≤ q.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

theorem aux_sym_3449 {p : ℕ} [Fact p.Prime] {ι : Type} {K : Type} [CommRing K] {γ γ' : ℝ}
    {Q : AuxStruct4 K (fun _ : ι => 2)} (hQ : Q ∈ submoduleDef_45 p (fun _ : ι => 2) K 1 γ) (h : γ ≤ γ') :
    Q ∈ submoduleDef_45 p (fun _ : ι => 2) K 1 γ' :=
  aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hQ a ha).trans h

theorem eq_of_mvpoly_lem_227 (K : Type) [CommRing K] (f : MvPolynomial ι K) :
    mvpolyAlgHomAevalDef_5 K f = rename auxDef_8925 f := by
  have h : mvpolyAlgHomAevalDef_5 K = (rename auxDef_8925 : MvPolynomial ι K →ₐ[K] _) :=
    algHom_ext fun l => by simp [mvpolyAlgHomAevalDef_5]
  rw [h]

theorem aux_injective_lem_383 :
    Function.Injective (auxDef_8925 : ι → aux_sym_384 (fun _ : ι => 2)) := fun l l' h => by
  simpa [auxDef_8925] using congrArg (fun v : aux_sym_384 (fun _ : ι => 2) => v.1.1) h

theorem mvpoly_mem_lem_28 (K : Type) [CommRing K] (f : MvPolynomial ι K) :
    mvpolyAlgHomAevalDef_5 K f ∈ submoduleDef_45 p (fun _ : ι => 2) K 1 (f.totalDegree / p) := by
  classical
  rw [aux_sym_6919]
  intro a ha
  rw [eq_of_mvpoly_lem_227, support_rename_of_injective aux_injective_lem_383] at ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have aux_sym_8921 : aux_sym_377 p 1 (Finsupp.mapDomain auxDef_8925 b) = (b.degree : ℝ) / p := by
    simp only [aux_sym_377, Finsupp.weight_apply]
    rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp [add_smul])]
    simp only [auxDef_8925, aux_sym_3308, Pi.one_apply, one_mul, nsmul_eq_mul]
    rw [Finsupp.degree_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ => ?_
    field_simp
    ring
  rw [aux_sym_8921]
  gcongr
  exact_mod_cast le_totalDegree hb

theorem aux_mem_lem_1487 (K : Type) [CommRing K] (l : ι) :
    (X (auxDef_11960 l) : AuxStruct4 K (fun _ : ι => 2)) ∈ submoduleDef_45 p (fun _ : ι => 2) K 1 1 := by
  rw [aux_sym_6919]
  intro a ha
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  classical
  rw [X, support_monomial] at ha
  split_ifs at ha with h
  · exact absurd ha (Finset.notMem_empty _)
  · rw [Finset.mem_singleton] at ha
    subst ha
    simp only [aux_sym_377, Finsupp.weight_apply]
    rw [Finsupp.sum_single_index (by simp)]
    simp [aux_sym_3308, auxDef_11960, hp0]

theorem aux_mem_lem_2416 (K : Type) [CommRing K] :
    (1 : AuxStruct4 K (fun _ : ι => 2)) ∈ submoduleDef_45 p (fun _ : ι => 2) K 1 0 := by
  rw [aux_sym_6919]
  intro a ha
  classical
  rw [← C_1, support_C] at ha
  split_ifs at ha
  · exact absurd ha (Finset.notMem_empty _)
  · rw [Finset.mem_singleton] at ha
    subst ha
    simp [aux_sym_377]

theorem aux_mem_lem_1973 (K : Type) [CommRing K] (m : ι →₀ ℕ) :
    auxDef_12741 K m ∈ submoduleDef_45 p (fun _ : ι => 2) K 1 m.degree := by
  classical
  have key : ∀ s : Finset ι, ∏ l ∈ s, (X (auxDef_11960 l) : AuxStruct4 K (fun _ : ι => 2)) ^ m l ∈
      submoduleDef_45 p (fun _ : ι => 2) K 1 (∑ l ∈ s, (m l : ℝ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using aux_mem_lem_2416 p K
    | insert l s hl ih =>
      rw [Finset.prod_insert hl, Finset.sum_insert hl]
      have h := aux_mem_lem_1507 (aux_mem_lem_1487 p K l) (m l)
      rw [mul_one] at h
      exact aux_sym_3570 h ih
  have h := key m.support
  rw [Finsupp.degree_apply, Nat.cast_sum]
  exact h

theorem coeff_sum_eq_of_mvpoly_lem_62 (K : Type) [CommRing K] (Q : MvPolynomial ι (MvPolynomial ι K)) :
    aux_decl_626 K Q = ∑ m ∈ Q.support, mvpolyAlgHomAevalDef_5 K (Q.coeff m) * auxDef_12741 K m := by
  rw [aux_decl_626, coe_eval₂Hom, eval₂_eq]
  rfl

variable [Fintype ι] [DecidableEq ι] (V : AuxNs426 ι)

omit [Fintype ι] [DecidableEq ι] in
theorem aeval_eq_of_mvpoly_lem_187 {R : Type} [CommRing R] [CharP R p] (x : ι → R)
    (G : MvPolynomial ι ℤ) : aeval x G ^ p = aeval (fun l => x l ^ p) G := by
  induction G using MvPolynomial.induction_on with
  | C n =>
    rw [← frobenius_def]
    simp only [eq_intCast, map_intCast]
  | add f g hf hg => rw [map_add, map_add, add_pow_char, hf, hg]
  | mul_X f l hf => rw [map_mul, map_mul, mul_pow, hf, aeval_X, aeval_X]

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem aeval_eq_of_mvpoly_lem_216 (K : Type) [CommRing K] (G : MvPolynomial ι ℤ) :
    mvpolyAlgHomAevalDef_5 K (map (Int.castRingHom K) G) = aeval (fun l => X (auxDef_8925 l)) G := by
  rw [mvpolyAlgHomAevalDef_5, ← algebraMap_int_eq, aeval_map_algebraMap]

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem coeff_lem_32 (K : Type) [CommRing K] (l : ι) :
    (aux_sym_3790 p (fun _ : ι => 2) K l).coeff 0 = X (auxDef_8925 l) := by
  simp [aux_sym_3790, auxDef_8925]

omit [Fintype ι] in
theorem aux_eq_lem_6560 :
    V.primeDef_119 p = mvpolyAlgHomAevalDef_5 (aux_sym_1256.aux_sym_7932 p) (map (Int.castRingHom _) V.Δ) ^ p := by
  have aux_sym_5406 := aeval_eq_of_mvpoly_lem_187 p (R := AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2))
    (fun l => X (auxDef_8925 l)) V.Δ
  rw [aeval_eq_of_mvpoly_lem_216]
  refine Eq.trans ?_ aux_sym_5406.symm
  rw [AuxNs426.primeDef_119, aux_sym_2528, ← algebraMap_int_eq, aeval_map_algebraMap]
  simp only [coeff_lem_32, Nat.add_one_sub_one, pow_one]
  rfl

omit [Fintype ι] in
theorem coeff_lem_77 (i : V.dependent) :
    (V.aux_decl_31 p i).coeff 0 =
      mvpolyAlgHomAevalDef_5 (aux_sym_1256.aux_sym_7932 p) (map (Int.castRingHom _) (V.eqn i)) := by
  rw [aeval_eq_of_mvpoly_lem_216, AuxNs426.aux_decl_31, ← WittVector.constantCoeff_apply, map_aeval,
    coe_eval₂Hom, aeval_def]
  congr 1
  exact RingHom.ext_int _ _

def wittMvpolyAevalDef_4 : MvPolynomial (Fin 2) ℤ :=
  aeval (fun v : Fin 2 × ℕ => if v.2 = 0 then (X v.1 : MvPolynomial (Fin 2) ℤ) else 0)
    (WittVector.wittAdd p 1)

theorem mvpoly_ne_zero_lem_24 (τ : Type) : (p : MvPolynomial τ ℤ) ≠ 0 := by
  rw [← map_natCast (C : ℤ →+* MvPolynomial τ ℤ) p]
  exact (map_ne_zero_iff _ (C_injective τ ℤ)).mpr
    (by exact_mod_cast (Fact.out : p.Prime).ne_zero)

theorem witt_mvpoly_lem_18 :
    (p : MvPolynomial (Fin 2 × ℕ) ℤ) * WittVector.wittAdd p 1 =
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) +
        (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (1, 1) +
        (X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p +
        (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p -
        ((X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) + X (1, 0)) ^ p := by
  have h := wittStructureInt_prop p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) 1
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right, rename_X,
    map_natCast] at h
  have h0 : wittStructureInt p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) 0 = X (0, 0) + X (1, 0) :=
    WittVector.wittAdd_zero (p := p)
  change (p : MvPolynomial (Fin 2 × ℕ) ℤ) * wittStructureInt p (X 0 + X 1) 1 = _
  rw [h0] at h
  linear_combination h

theorem mvpoly_lem_250 :
    (p : MvPolynomial (Fin 2) ℤ) * wittMvpolyAevalDef_4 p =
      (X 0 : MvPolynomial (Fin 2) ℤ) ^ p + (X 1 : MvPolynomial (Fin 2) ℤ) ^ p -
        ((X 0 : MvPolynomial (Fin 2) ℤ) + X 1) ^ p := by
  have h := congrArg
    (aeval (fun v : Fin 2 × ℕ => if v.2 = 0 then (X v.1 : MvPolynomial (Fin 2) ℤ) else 0))
    (witt_mvpoly_lem_18 p)
  simpa [wittMvpolyAevalDef_4] using h

theorem witt_mvpoly_eq_lem_2 :
    WittVector.wittAdd p 1 = (X (0, 1) : MvPolynomial (Fin 2 × ℕ) ℤ) + X (1, 1) +
      rename (fun i : Fin 2 => (i, (0 : ℕ))) (wittMvpolyAevalDef_4 p) := by
  apply mul_left_cancel₀ (mvpoly_ne_zero_lem_24 p _)
  have h1 := congrArg (rename (fun i : Fin 2 => (i, (0 : ℕ)))) (mvpoly_lem_250 p)
  simp only [map_mul, map_natCast, map_add, map_sub, map_pow, rename_X] at h1
  rw [witt_mvpoly_lem_18]
  linear_combination -h1

theorem witt_mvpoly_lem_8 :
    (p : MvPolynomial (Fin 2 × ℕ) ℤ) * WittVector.wittMul p 1 =
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) *
        ((X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (1, 1) +
        (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (0, 1) +
        (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1)) := by
  have h := wittStructureInt_prop p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 1
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right, rename_X,
    map_natCast] at h
  have h0 : wittStructureInt p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 0 = X (0, 0) * X (1, 0) :=
    WittVector.wittMul_zero (p := p)
  change (p : MvPolynomial (Fin 2 × ℕ) ℤ) * wittStructureInt p (X 0 * X 1) 1 = _
  rw [h0] at h
  linear_combination h

theorem witt_mvpoly_eq_lem :
    WittVector.wittMul p 1 = (X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (1, 1) +
      (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (0, 1) +
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1) :=
  mul_left_cancel₀ (mvpoly_ne_zero_lem_24 p _) (witt_mvpoly_lem_8 p)

theorem coeff_eq_of_witt_lem_5 {R : Type} [CommRing R] (x y : WittVector p R) :
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 +
      eval₂Hom (Int.castRingHom R) ![x.coeff 0, y.coeff 0] (wittMvpolyAevalDef_4 p) := by
  rw [WittVector.add_coeff, witt_mvpoly_eq_lem_2]
  have hf : (Function.uncurry ![x.coeff, y.coeff] ∘ fun i : Fin 2 => (i, (0 : ℕ))) =
      ![x.coeff 0, y.coeff 0] := by
    funext i; fin_cases i <;> rfl
  simp only [WittVector.peval, map_add, aeval_X, aeval_rename, hf]
  rfl

theorem coeff_lem_2 {R : Type} [CommRing R] [CharP R p] (x y : WittVector p R) :
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 := by
  rw [WittVector.mul_coeff, witt_mvpoly_eq_lem]
  simp [WittVector.peval, Function.uncurry]

theorem mvpoly_le_lem_21 : (wittMvpolyAevalDef_4 p).totalDegree ≤ p := by
  by_cases h0 : wittMvpolyAevalDef_4 p = 0
  · rw [h0, totalDegree_zero]; exact Nat.zero_le _
  have h := mvpoly_lem_250 p
  have hC : (p : MvPolynomial (Fin 2) ℤ) = C (p : ℤ) := by simp
  rw [hC] at h
  have e : (C (p : ℤ) * wittMvpolyAevalDef_4 p).totalDegree = (wittMvpolyAevalDef_4 p).totalDegree := by
    rw [totalDegree_mul_of_isDomain (by
      rw [Ne, C_eq_zero]; exact_mod_cast (Fact.out : p.Prime).ne_zero) h0, totalDegree_C,
      zero_add]
  rw [← e, h]
  refine (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
  · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X]; simp)
  · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X]; simp)
  · refine (totalDegree_pow _ _).trans ?_
    have := totalDegree_add (X 0 : MvPolynomial (Fin 2) ℤ) (X 1)
    rw [totalDegree_X, totalDegree_X] at this
    simpa using Nat.mul_le_mul_left p this

omit [Fintype ι] [DecidableEq ι] in
theorem mvpoly_eval_le_lem_2 {σ K : Type} [CommRing K] (q : MvPolynomial σ ℤ)
    (v : σ → MvPolynomial ι K) (D : ℕ) (aux_sym_6589 : ∀ s, (v s).totalDegree ≤ D) :
    (eval₂Hom (Int.castRingHom _) v q).totalDegree ≤ q.totalDegree * D := by
  classical
  conv_lhs => rw [q.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [coe_eval₂Hom, eval₂_monomial]
  refine (totalDegree_mul _ _).trans ?_
  have h1 : ((Int.castRingHom (MvPolynomial ι K)) (q.coeff m)).totalDegree = 0 := by
    rw [eq_intCast, ← map_intCast (C : K →+* MvPolynomial ι K), totalDegree_C]
  rw [h1, zero_add, Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ s ∈ m.support, (v s ^ m s).totalDegree ≤ ∑ s ∈ m.support, m s * D :=
        Finset.sum_le_sum fun s _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (aux_sym_6589 s))
    _ = m.degree * D := by rw [← Finset.sum_mul]; rfl
    _ ≤ q.totalDegree * D := Nat.mul_le_mul_right _ (le_totalDegree hm)

omit [Fintype ι] [DecidableEq ι] in
theorem aeval_eval_eq_of_mvpoly_lem_51 {R : Type} [CommRing R] [Algebra (aux_sym_1256.aux_sym_7932 p) R]
    (g : ι → R) (f : MvPolynomial ι ℤ) :
    aeval g (map (Int.castRingHom (aux_sym_1256.aux_sym_7932 p)) f) = eval₂Hom (Int.castRingHom R) g f := by
  rw [aeval_def, eval₂_map, coe_eval₂Hom]
  congr 1
  exact RingHom.ext_int _ _

omit [Fintype ι] [DecidableEq ι] in
theorem of_mvpoly_lem_196 (f : MvPolynomial ι ℤ) :
    aux_sym_2528 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) (map (Int.castRingHom _) f) =
      mvpolyAlgHomAevalDef_5 (aux_sym_1256.aux_sym_7932 p) (map (Int.castRingHom _) f) ^ p := by
  have hu : ∀ l : ι, (aux_sym_3790 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) l).coeff 0 ^ p ^ (2 - 1) =
      (X (auxDef_8925 l) : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2)) ^ p := by
    intro l
    simp [aux_sym_3790, WittVector.coeff_mk, auxDef_8925]
  have hf : ∀ y : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2),
      y ^ p = frobenius (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2)) p y := fun y =>
    (frobenius_def _ _).symm
  rw [aux_sym_2528, mvpolyAlgHomAevalDef_5, aeval_eval_eq_of_mvpoly_lem_51, aeval_eval_eq_of_mvpoly_lem_51, hf, coe_eval₂Hom,
    coe_eval₂Hom, hom_eval₂]
  congr 1
  · exact RingHom.ext_int _ _
  · funext l; rw [hu l]; exact hf _

def AuxNs4523 (D : ℕ) (G : MvPolynomial ι ℤ) : Prop :=
  (aeval (aux_sym_3790 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p)) G).coeff 0 =
      mvpolyAlgHomAevalDef_5 (aux_sym_1256.aux_sym_7932 p) (map (Int.castRingHom _) G) ∧
    (map (Int.castRingHom (aux_sym_1256.aux_sym_7932 p)) G).totalDegree ≤ D ∧
    ∃ h : MvPolynomial ι (aux_sym_1256.aux_sym_7932 p), h.totalDegree ≤ p * D ∧
      (aeval (aux_sym_3790 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p)) G).coeff 1 =
        ∑ j : ι, aux_sym_2528 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) (map (Int.castRingHom _) (pderiv j G)) *
          X (auxDef_11960 j) + mvpolyAlgHomAevalDef_5 (aux_sym_1256.aux_sym_7932 p) h

omit [DecidableEq ι] in
theorem AuxNs4523.mono {D D' : ℕ} {G : MvPolynomial ι ℤ} (hG : AuxNs4523 p D G)
    (h : D ≤ D') : AuxNs4523 p D' G := by
  obtain ⟨h0, hd, q, hq, h1⟩ := hG
  exact ⟨h0, hd.trans h, q, hq.trans (Nat.mul_le_mul_left _ h), h1⟩

omit [DecidableEq ι] in
theorem mvpoly_lem_259 (c : ℤ) : AuxNs4523 p 0 (C c : MvPolynomial ι ℤ) := by
  have e : (aeval (aux_sym_3790 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p)) (C c : MvPolynomial ι ℤ)) =
      WittVector.map (algebraMap (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2)))
        (c : WittVector p (aux_sym_1256.aux_sym_7932 p)) := by
    rw [aeval_C, map_intCast]; rfl
  refine ⟨?_, ?_, C ((c : WittVector p (aux_sym_1256.aux_sym_7932 p)).coeff 1), ?_, ?_⟩
  · rw [e, WittVector.map_coeff, map_C, mvpolyAlgHomAevalDef_5, aeval_C]
    congr 1
    rw [← WittVector.constantCoeff_apply, map_intCast]
    simp
  · rw [map_C, totalDegree_C]
  · rw [totalDegree_C]; exact Nat.zero_le _
  · rw [e, WittVector.map_coeff, mvpolyAlgHomAevalDef_5, aeval_C]
    simp

omit [DecidableEq ι] in
theorem aux_lem_21947 (l : ι) : AuxNs4523 p 1 (X l) := by
  refine ⟨?_, ?_, 0, by simp, ?_⟩
  · simp [aux_sym_3790, WittVector.coeff_mk, mvpolyAlgHomAevalDef_5, auxDef_8925]
  · rw [map_X]; exact (totalDegree_X _).le
  · rw [aeval_X, map_zero, add_zero, Finset.sum_eq_single l]
    · simp [aux_sym_3790, WittVector.coeff_mk, auxDef_11960]
    · intro j _ hj
      rw [pderiv_X_of_ne (Ne.symm hj)]
      simp
    · simp

omit [Fintype ι] [DecidableEq ι] in
theorem eval_of_mvpoly_lem_12 {σ : Type} (q : MvPolynomial σ ℤ)
    (v : σ → MvPolynomial ι (aux_sym_1256.aux_sym_7932 p)) :
    mvpolyAlgHomAevalDef_5 (aux_sym_1256.aux_sym_7932 p) (eval₂Hom (Int.castRingHom _) v q) =
      eval₂Hom (Int.castRingHom _) (fun s => mvpolyAlgHomAevalDef_5 (aux_sym_1256.aux_sym_7932 p) (v s)) q := by
  change (mvpolyAlgHomAevalDef_5 (aux_sym_1256.aux_sym_7932 p)).toRingHom (eval₂ _ v q) = eval₂ _ _ q
  rw [hom_eval₂]
  congr 1
  exact RingHom.ext_int _ _

omit [DecidableEq ι] in
theorem AuxNs4523.add {D : ℕ} {G H : MvPolynomial ι ℤ} (hG : AuxNs4523 p D G)
    (hH : AuxNs4523 p D H) : AuxNs4523 p D (G + H) := by
  obtain ⟨h_step_41509, h_step_43943, h_step_3515, h_step_4172, aux_sym_4939⟩ := hG
  obtain ⟨h_step_8519, h_step_46829, h_step_37670, h_step_370, h_step_6656⟩ := hH
  have aux_sym_6589 : (fun s => mvpolyAlgHomAevalDef_5 (aux_sym_1256.aux_sym_7932 p)
      (![map (Int.castRingHom (aux_sym_1256.aux_sym_7932 p)) G, map (Int.castRingHom (aux_sym_1256.aux_sym_7932 p)) H] s)) =
      ![(aeval (aux_sym_3790 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p)) G).coeff 0,
        (aeval (aux_sym_3790 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p)) H).coeff 0] := by
    funext s; fin_cases s
    · exact h_step_41509.symm
    · exact h_step_8519.symm
  refine ⟨?_, ?_, h_step_3515 + h_step_37670 + eval₂Hom (Int.castRingHom _)
    ![map (Int.castRingHom (aux_sym_1256.aux_sym_7932 p)) G, map (Int.castRingHom (aux_sym_1256.aux_sym_7932 p)) H]
    (wittMvpolyAevalDef_4 p), ?_, ?_⟩
  · rw [map_add, WittVector.add_coeff_zero, h_step_41509, h_step_8519, map_add, map_add]
  · rw [map_add]; exact (totalDegree_add _ _).trans (max_le h_step_43943 h_step_46829)
  · refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans
      (max_le h_step_4172 h_step_370)) ?_)
    refine (mvpoly_eval_le_lem_2 _ _ D ?_).trans
      (Nat.mul_le_mul_right _ (mvpoly_le_lem_21 p))
    intro s; fin_cases s
    · exact h_step_43943
    · exact h_step_46829
  · rw [map_add, coeff_eq_of_witt_lem_5, aux_sym_4939, h_step_6656, map_add, map_add, eval_of_mvpoly_lem_12, aux_sym_6589]
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    ring

omit [DecidableEq ι] in
theorem AuxNs4523.mul {D E : ℕ} {G H : MvPolynomial ι ℤ} (hG : AuxNs4523 p D G)
    (hH : AuxNs4523 p E H) : AuxNs4523 p (D + E) (G * H) := by
  obtain ⟨h_step_41509, h_step_43943, h_step_3515, h_step_4172, aux_sym_4939⟩ := hG
  obtain ⟨h_step_8519, h_step_46829, h_step_37670, h_step_370, h_step_6656⟩ := hH
  refine ⟨?_, ?_, map (Int.castRingHom (aux_sym_1256.aux_sym_7932 p)) G ^ p * h_step_37670 +
    map (Int.castRingHom (aux_sym_1256.aux_sym_7932 p)) H ^ p * h_step_3515, ?_, ?_⟩
  · rw [map_mul, WittVector.mul_coeff_zero, h_step_41509, h_step_8519, map_mul, map_mul]
  · rw [map_mul]; exact (totalDegree_mul _ _).trans (Nat.add_le_add h_step_43943 h_step_46829)
  · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have := (totalDegree_pow (map (Int.castRingHom (aux_sym_1256.aux_sym_7932 p)) G) p).trans
        (Nat.mul_le_mul_left p h_step_43943)
      nlinarith
    · refine (totalDegree_mul _ _).trans ?_
      have := (totalDegree_pow (map (Int.castRingHom (aux_sym_1256.aux_sym_7932 p)) H) p).trans
        (Nat.mul_le_mul_left p h_step_46829)
      nlinarith
  · rw [map_mul, coeff_lem_2, h_step_41509, h_step_8519, aux_sym_4939, h_step_6656, ← of_mvpoly_lem_196,
      ← of_mvpoly_lem_196]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul,
      Finset.sum_add_distrib, of_mvpoly_lem_196]
    simp only [Finset.mul_sum, mul_add]
    simp only [mul_assoc, map_pow]
    ring

omit [DecidableEq ι] in
theorem mvpoly_lem_37 (l : ι) (e : ℕ) :
    AuxNs4523 p e ((X l : MvPolynomial ι ℤ) ^ e) := by
  induction e with
  | zero => rw [pow_zero, ← C_1]; exact mvpoly_lem_259 p 1
  | succ e ih => rw [pow_succ]; exact ih.mul p (aux_lem_21947 p l)

omit [DecidableEq ι] in
theorem aux_lem_9227 (m : ι →₀ ℕ) (c : ℤ) :
    AuxNs4523 p m.degree (monomial m c) := by
  classical
  rw [monomial_eq, Finsupp.prod]
  have aux_sym_8200 : ∀ s : Finset ι, AuxNs4523 p (∑ l ∈ s, m l)
      (∏ l ∈ s, (X l : MvPolynomial ι ℤ) ^ m l) := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty, Finset.sum_empty, ← C_1]; exact mvpoly_lem_259 p 1
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (mvpoly_lem_37 p a (m a)).mul p ih
  have := (mvpoly_lem_259 p c).mul p (aux_sym_8200 m.support)
  rw [zero_add] at this
  exact this

omit [DecidableEq ι] in
theorem mvpoly_lem_316 (G : MvPolynomial ι ℤ) :
    AuxNs4523 p G.totalDegree G := by
  classical
  conv => enter [3]; rw [G.as_sum]
  have h0 := (mvpoly_lem_259 (ι := ι) p 0).mono p (Nat.zero_le G.totalDegree)
  rw [C_0] at h0
  exact Finset.sum_induction _ (AuxNs4523 p G.totalDegree) (fun _ _ ha hb => ha.add p hb) h0
    fun m hm => (aux_lem_9227 p m _).mono p (le_totalDegree hm)

theorem mvpoly_coeff_le_lem_40 (i : V.dependent) :
    ∃ h : MvPolynomial ι (aux_sym_1256.aux_sym_7932 p), h.totalDegree ≤ p * (V.eqn i).totalDegree ∧
      (V.aux_decl_31 p i).coeff 1 = ∑ j, aux_sym_2528 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p)
        (map (Int.castRingHom _) (pderiv j (V.eqn i))) * X (auxDef_11960 j) +
        mvpolyAlgHomAevalDef_5 (aux_sym_1256.aux_sym_7932 p) h := by
  obtain ⟨-, -, h, hh, he⟩ := mvpoly_lem_316 p (V.eqn i)
  exact ⟨h, hh, he⟩

end AuxNs5837

end aux_sym_5167.aux_sym_6953
