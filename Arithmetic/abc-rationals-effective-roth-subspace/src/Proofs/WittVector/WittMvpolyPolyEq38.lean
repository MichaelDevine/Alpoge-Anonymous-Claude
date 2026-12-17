import Proofs.WittVector.WittNumberFieldPlaceDefs4

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs896
open aux_sym_5167 aux_sym_5167.V aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.V.aux_sym_7037
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

section Degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

omit [Fact p.Prime] in
private theorem aux_eq_lem_12342 (ω : ι → ℝ) (a b : aux_sym_87 dep) : aux_sym_377 p ω (a + b) = aux_sym_377 p ω a + aux_sym_377 p ω b
    := by
  simp [aux_sym_377, map_add]

private theorem aux_mem_lem_262 {ω : ι → ℝ} {x y : ℝ} {Q : AuxStruct4 K dep} (hQ : Q ∈ submoduleDef_45 p dep K ω x) (h : x
    ≤ y) :
    Q ∈ submoduleDef_45 p dep K ω y :=
  aux_sym_6919.2 fun b hb => (aux_sym_6919.1 hQ b hb).trans h

private theorem aux_mem_lem_490 {ω : ι → ℝ} {x y : ℝ} {P Q : AuxStruct4 K dep} (hP : P ∈ submoduleDef_45 p dep K ω x)
    (hQ : Q ∈ submoduleDef_45 p dep K ω y) : P * Q ∈ submoduleDef_45 p dep K ω (x + y) := by
  classical
  rw [aux_sym_6919] at hP hQ ⊢
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.1 (support_mul P Q ha)
  rw [aux_eq_lem_12342]
  exact add_le_add (hP b hb) (hQ c hc)

private theorem aux_mem_lem_2416 (ω : ι → ℝ) : (1 : AuxStruct4 K dep) ∈ submoduleDef_45 p dep K ω 0 := by
  rw [aux_sym_6919]
  intro a ha
  rw [← C_1, C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  simp [aux_sym_377]

private theorem aux_mem_lem_2285 {ω : ι → ℝ} {x : ℝ} {P : AuxStruct4 K dep} (hP : P ∈ submoduleDef_45 p dep K ω x) (k :
    ℕ) :
    P ^ k ∈ submoduleDef_45 p dep K ω (k * x) := by
  induction k with
  | zero => simpa using aux_mem_lem_2416 ω
  | succ k ih =>
    rw [pow_succ]
    have h := aux_mem_lem_490 ih hP
    rwa [show (k : ℝ) * x + x = ((k + 1 : ℕ) : ℝ) * x by push_cast; ring] at h

private theorem aux_mem_lem_803 (ω : ι → ℝ) (v : aux_sym_384 dep) : (X v : AuxStruct4 K dep) ∈ submoduleDef_45 p dep K ω (ω v.1.1 *
    aux_sym_3308 p v) := by
  rw [aux_sym_6919]
  intro a ha
  have ha' : a ∈ (monomial (Finsupp.single v 1) (1 : K)).support := ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha')]
  simp [aux_sym_377, Finsupp.weight_apply, Finsupp.sum_single_index]

omit [Fact p.Prime] in
private theorem aux_le_lem_9177 (a : aux_sym_87 dep) : 0 ≤ aux_sym_377 p (1 : ι → ℝ) a := by
  unfold aux_sym_377
  rw [Finsupp.weight_apply]
  exact Finset.sum_nonneg fun v _ =>
    nsmul_nonneg (by simp only [Pi.one_apply, one_mul, aux_sym_3308]; positivity) _

end Degrees

section Growth
variable {a : ℕ} {G : ℕ → ℕ}

private theorem aux_le_lem_4812 (hG : AuxNs6762 a G) (x : ℕ) : (x + 2) ^ 2 ≤ G x := by
  calc (x + 2) ^ 2 ≤ (a + x + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) (le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 10 ≤
          a + 10) 2))
    _ = aux_sym_6031 a x := rfl
    _ ≤ G x := hG.2 x

private theorem aux_le_lem_7225 (hG : AuxNs6762 a G) {u v z : ℕ} (hu : u ≤ z) (aux_sym_6589 : v ≤ z) : u + v + u *
    v ≤ G z := by
  have := aux_le_lem_4812 hG z
  nlinarith [Nat.mul_le_mul hu aux_sym_6589]

private theorem aux_le_lem_5421 (hG : AuxNs6762 a G) {i j x y : ℕ} (hij : i ≤ j) (hxy : x ≤ y) :
    G^[i] x ≤ G^[j] y := by
  have aux_sym_5024 : ∀ k z, G^[k] z ≤ G^[k + 1] z := fun k z => by
    rw [Function.iterate_succ_apply']
    have := aux_le_lem_4812 hG (G^[k] z)
    nlinarith
  calc G^[i] x ≤ G^[i] y := (hG.1.iterate i) hxy
    _ ≤ G^[j] y := by
      induction hij with
      | refl => exact le_rfl
      | step _ ih => exact ih.trans (aux_sym_5024 _ _)

private theorem aux_le_lem_1543 (hG : AuxNs6762 a G) {i x y : ℕ} (h : x ≤ G^[i] y) : G x ≤ G^[i + 1] y
    := by
  rw [Function.iterate_succ_apply']
  exact hG.1 h

end Growth

section Points
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} {s : ℕ}

private theorem of_mvpoly_ideal_lem_42 {I : Ideal (MvPolynomial γ ℤ)} {c : γ → WittVector p (aux_sym_7932 p)} (hc :
    mvpolyIdealAevalDef_2 I c)
    (S : Type) [CommRing S] [Algebra (aux_sym_7932 p) S] :
    mvpolyIdealAevalDef_2 I fun g => WittVector.map (algebraMap (aux_sym_7932 p) S) (c g) := by
  intro f hf
  have h := congrArg (WittVector.map (algebraMap (aux_sym_7932 p) S)) (hc f hf)
  rw [map_zero] at h
  rw [← h, MvPolynomial.aeval_def, MvPolynomial.aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

end Points

section h_step_15180
variable {a : ℕ} {G : ℕ → ℕ}

private theorem aux_le_lem_2566 (hG : AuxNs6762 a G) (x : ℕ) : (a + x + 2) ^ 4 ≤ G x := by
  calc (a + x + 2) ^ 4 ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) (le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 10 ≤
          a + 10) 2))
    _ = aux_sym_6031 a x := rfl
    _ ≤ G x := hG.2 x

private theorem aux_le_lem_11 (hG : AuxNs6762 a G) {u i j x : ℕ} (h : u ≤ G^[i] x) (hij : i ≤ j) : u
    ≤ G^[j] x :=
  h.trans (aux_le_lem_5421 hG hij le_rfl)

private theorem aux_le_lem_9459 (hG : AuxNs6762 a G) {u v i x : ℕ} (hu : u ≤ G^[i] x) (aux_sym_6589 : v ≤ G^[i] x) :
    u + v ≤ G^[i + 1] x := by
  have := aux_le_lem_7225 hG hu aux_sym_6589
  rw [Function.iterate_succ_apply']
  omega

private theorem aux_le_lem_5201 (hG : AuxNs6762 a G) {u v i x : ℕ} (hu : u ≤ G^[i] x) (aux_sym_6589 : v ≤ G^[i] x) :
    u * v ≤ G^[i + 1] x := by
  have := aux_le_lem_7225 hG hu aux_sym_6589
  rw [Function.iterate_succ_apply']
  omega

private theorem aux_le_lem_7639 (hG : AuxNs6762 a G) (i x : ℕ) : x ≤ G^[i] x :=
  aux_le_lem_5421 hG (Nat.zero_le i) le_rfl

end h_step_15180

section auxDef_2724
variable {γ Φ : Type} {s : ℕ}

private theorem of_mvpoly_lem_195 {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : g ≤ g') (hP :
    aux_sym_388 g P) :
    aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem of_mvpoly_poly_lem_91 {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)} {g g' : ℕ} (h :
    g ≤ g')
    (hq : AuxNs4315 g q) : AuxNs4315 g' q :=
  ⟨hq.1.trans h, fun k => of_mvpoly_lem_195 h (hq.2 k)⟩

private theorem of_mvpoly_ideal_lem_34 [Fintype γ] [Fintype Φ] {𝓜 : aux_sym_8528.AuxNs6735 γ s Φ Unit} {I : Ideal
    (MvPolynomial
    γ ℤ)} {g g' : ℕ}
    (hV : AuxNs91 g 𝓜 I) (h : g ≤ g') : AuxNs91 g' 𝓜 I :=
  ⟨hV.1, hV.2.1, hV.2.2.1.trans h, of_mvpoly_lem_195 h hV.2.2.2.1, of_mvpoly_poly_lem_91 h hV.2.2.2.2.1,
    fun f => of_mvpoly_poly_lem_91 h (hV.2.2.2.2.2.1 f), fun β => of_mvpoly_lem_195 h (hV.2.2.2.2.2.2
        β)⟩

private theorem mvpoly_eval_le_lem_5 {σ τ R : Type} [CommRing R] (F : MvPolynomial σ ℤ)
    (x : σ → MvPolynomial τ R) (hx : ∀ i, (x i).totalDegree ≤ 1) :
    (eval₂ (Int.castRingHom _) x F).totalDegree ≤ F.totalDegree := by
  rw [eval₂_eq]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  have h0 : ((Int.castRingHom (MvPolynomial τ R)) (F.coeff d)).totalDegree = 0 := by
    rw [eq_intCast, ← map_intCast (C : R →+* MvPolynomial τ R), totalDegree_C]
  calc _ ≤ 0 + ∑ i ∈ d.support, (x i ^ d i).totalDegree :=
        (totalDegree_mul _ _).trans (add_le_add h0.le (totalDegree_finsetProd _ _))
    _ ≤ ∑ i ∈ d.support, d i := by
        rw [zero_add]
        exact Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (by nlinarith [hx i])
    _ ≤ F.totalDegree := le_totalDegree hd

end auxDef_2724

section Sections
variable {p : ℕ} [Fact p.Prime] {γ Φ η ψ ζ : Type} [Fintype η] {s : ℕ} {𝓜 : aux_sym_8528.AuxNs6735 γ s
    Φ Unit}
  {I : Ideal (MvPolynomial γ ℤ)} {𝒞 : AuxNs471 Φ η ψ ζ} {n : ℕ} {c : γ → WittVector p (aux_sym_7932 p)}

private def auxDef_8091 {ι : Type} (hn : 0 < n) (l : ι) : aux_sym_384 fun _ : ι => n := ⟨(l, 0), hn⟩

private theorem aux_mem_lem_70 {ι : Type} (hn : 0 < n) (l : ι) :
    (X (auxDef_8091 hn l) : aux_sym_8528.auxDef_4972 (aux_sym_7932 p) n ι) ∈ submoduleDef_45 p
        (fun _ : ι => n) (aux_sym_7932 p) 1 (1 / (p : ℝ) ^ (n - 1))
        := by
  have h := aux_mem_lem_803 (p := p) (K := aux_sym_7932 p) (1 : ι → ℝ) (auxDef_8091 (n := n) hn l)
  convert h using 1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [Pi.one_apply, one_mul, aux_sym_3308, auxDef_8091, zero_add, pow_one, Nat.add_sub_cancel]
  congr 1
  rw [one_div, ← inv_pow, eq_div_iff (pow_ne_zero _ hp), inv_pow, pow_succ, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ hp), one_mul]

private theorem coeff_of_witt_lem_6 {S : Type} [CommRing S] (x : WittVector p S) (k : ℕ) :
    (x ^ k).coeff 0 = x.coeff 0 ^ k := map_pow WittVector.constantCoeff x k

private theorem aux_lem_11603 {b D k k' : ℕ} {P : aux_sym_8528.auxDef_4972 (aux_sym_7932 p) n Φ} (hP :
    AuxNs6166 𝓜 𝒞 p n c b D
    k P)
    (hk : k ≤ k') : AuxNs6166 𝓜 𝒞 p n c b D k' P := fun f =>
  let ⟨R, hR, aux_sym_6589⟩ := hP f
  ⟨R, aux_mem_lem_262 hR (by exact_mod_cast hk), aux_sym_6589⟩

private theorem aux_lem_9253 {S : Type} [CommRing S] (A E Y W x₁ x₂ : S) (D r q i N : ℕ) (hN : r *
    q = i + N)
    (hYW : Y * W = 1) : (A * Y ^ D) ^ q * E * (x₁ - x₂) ^ i =
      (A * Y ^ (D + r)) ^ q * (E * ((x₁ * W - x₂ * W) ^ i * W ^ N)) := by
  have key : Y ^ (r * q) * W ^ i * W ^ N = 1 := by
    rw [mul_assoc, ← pow_add, ← hN, ← mul_pow, hYW, one_pow]
  have e1 : (A * Y ^ (D + r)) ^ q = (A * Y ^ D) ^ q * Y ^ (r * q) := by
    rw [pow_add, ← mul_assoc, mul_pow (A * Y ^ D), ← pow_mul]
  have e2 : (x₁ * W - x₂ * W) ^ i = (x₁ - x₂) ^ i * W ^ i := by rw [← sub_mul, mul_pow]
  rw [e1, e2]
  linear_combination (-((A * Y ^ D) ^ q * E * (x₁ - x₂) ^ i)) * key

private theorem aux_lem_23030 (hn : 0 < n) (hH : mvpolyPolyIdealDef_13 𝓜 I) (hc :
    mvpolyIdealAevalDef_2 I c) {b D
    k : ℕ}
    {P : aux_sym_8528.auxDef_4972 (aux_sym_7932 p) n Φ} (hP : AuxNs6166 𝓜 𝒞 p n c b D k P) (a₁ a₂ : Φ) {i r : ℕ}
        (hir : i ≤ r) :
    AuxNs6166 𝓜 𝒞 p n c b (D + r) (k + r) (P * (X (auxDef_8091 hn a₁) - X (auxDef_8091 hn a₂)) ^ i)
        := by
  intro f
  obtain ⟨R, hR, h_step_37551⟩ := hP f
  have aux_sym_1386 : 1 ≤ p ^ (n - 1) := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have h_step_528 : i ≤ r * p ^ (n - 1) := hir.trans (Nat.le_mul_of_pos_right r aux_sym_1386)
  let Z : Option Φ → aux_sym_8528.auxDef_4972 (aux_sym_7932 p) n (ζ ⊕ Option Φ) :=
      fun o => X (auxDef_8091 hn (Sum.inr o))
  refine ⟨R * ((Z (some a₁) - Z (some a₂)) ^ i * Z none ^ (r * p ^ (n - 1) - i)), ?_, ?_⟩
  · have hw := fun o => aux_mem_lem_70 (p := p) hn (Sum.inr o : ζ ⊕ Option Φ)
    have h := aux_mem_lem_490 hR (aux_mem_lem_490 (aux_mem_lem_2285 (Submodule.sub_mem _ (hw (some
        a₁)) (hw (some a₂))) i)
      (aux_mem_lem_2285 (hw none) (r * p ^ (n - 1) - i)))
    refine aux_mem_lem_262 h (le_of_eq ?_)
    have hp : (p : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out :
        p.Prime).ne_zero)
    rw [Nat.cast_sub h_step_528]
    push_cast
    field_simp
    ring
  · intro S _ _ T Θ v u aux_sym_2202
    have hinv := (hH _ _ T Θ v (of_mvpoly_ideal_lem_42 hc S) aux_sym_2202.1 aux_sym_2202.2.1 aux_sym_2202.2.2).2.1 f.2
    have hYW : (v f.2).coeff 0 * (v (𝓜.inv f.2)).coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, hinv, WittVector.one_coeff_zero]
    obtain ⟨N, hN⟩ : ∃ N, r * p ^ (n - 1) = i + N := ⟨_, (Nat.add_sub_cancel' h_step_528).symm⟩
    rw [map_mul, map_pow, map_sub, h_step_37551 S T Θ v u aux_sym_2202, hN, Nat.add_sub_cancel_left]
    simp only [aux_sym_530, AuxNs471.auxDef_10592, AuxNs471.optionDef_88, WittVector.mul_coeff_zero,
        coeff_of_witt_lem_6, Z,
      map_mul, map_pow, map_sub, aux_lem_23598]
    simp only [auxDef_8091, Sum.elim_inr, Option.elim_some, Option.elim_none,
        WittVector.mul_coeff_zero, one_mul]
    exact aux_lem_9253 _ _ _ _ _ _ _ _ _ _ _ hN hYW

end Sections

section Discriminant
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} {s : ℕ} {n : ℕ}

private def wittMvpolyCoeffDef_3 (𝓜 : aux_sym_8528.AuxNs6735 γ s Φ Unit) (c : γ → WittVector p (aux_sym_7932 p)) (q : ℕ) :
    MvPolynomial (Fin
    s) (aux_sym_7932 p) :=
  eval₂ (Int.castRingHom _) (Sum.elim (fun g => C ((c g).coeff 0 ^ q)) X) 𝓜.dl

private theorem mvpoly_le_of_witt_lem_2 (𝓜 : aux_sym_8528.AuxNs6735 γ s Φ Unit) (c : γ → WittVector p (aux_sym_7932
    p)) (q : ℕ) :
    (wittMvpolyCoeffDef_3 𝓜 c q).totalDegree ≤ 𝓜.dl.totalDegree :=
  mvpoly_eval_le_lem_5 _ _ fun i => by
    cases i with
    | inl g => simp only [Sum.elim_inl, totalDegree_C, zero_le_one]
    | inr l => simp only [Sum.elim_inr, totalDegree_X, le_refl]

private theorem coeff_aeval_of_mvpoly_lem_6 (hn : 0 < n) {S : Type} [CommRing S] [Algebra (aux_sym_7932 p) S] (T : aux_sym_3628 p (Fin s)
    S)
    (h : MvPolynomial (Fin s) (aux_sym_7932 p)) :
    ev (aux_sym_7932 p) (fun _ : Fin s => n) T (aux_sym_2528 p (fun _ : Fin s => n) (aux_sym_7932 p) h) =
      aeval (fun l => (T l).coeff 0 ^ p ^ (n - 1)) h := by
  have : (ev (aux_sym_7932 p) (fun _ : Fin s => n) T).comp (aux_sym_2528 p (fun _ : Fin s => n) (aux_sym_7932 p)) =
      aeval fun l => (T l).coeff 0 ^ p ^ (n - 1) := by
    refine algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, aux_sym_2528, aeval_X, aeval_X, map_pow]
    congr 1
    have hu : (aux_sym_3790 p (fun _ : Fin s => n) (aux_sym_7932 p) l).coeff 0 = X (auxDef_8091 hn l) := by
      simp [aux_sym_3790, hn, auxDef_8091]
    rw [hu, aux_lem_23598]
    rfl
  exact DFunLike.congr_fun this h

private theorem witt_alg_hom_lem_4 (hn : 0 < n) (𝓜 : aux_sym_8528.AuxNs6735 γ s Φ Unit) (c : γ → WittVector
    p (aux_sym_7932 p)) {S
    : Type}
    [CommRing S] [Algebra (aux_sym_7932 p) S] [CharP S p] (T : aux_sym_3628 p (Fin s) S) :
    ev (aux_sym_7932 p) (fun _ : Fin s => n) T (aux_sym_2528 p (fun _ : Fin s => n) (aux_sym_7932 p) (wittMvpolyCoeffDef_3 𝓜 c (p ^ (n - 1))))
        =
      (aux_sym_416
          (fun g => WittVector.map (algebraMap (aux_sym_7932 p) S) (c g)) T 𝓜.dl).coeff 0 ^ p ^ (n - 1)
          := by
  have : ExpChar S p := ExpChar.prime (Fact.out : p.Prime)
  rw [coeff_aeval_of_mvpoly_lem_6 hn, wittMvpolyCoeffDef_3]
  have key : (aeval (fun l => (T l).coeff 0 ^ p ^ (n - 1)) : MvPolynomial (Fin s) (aux_sym_7932 p) →ₐ[aux_sym_7932 p]
      S).toRingHom.comp
      (eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C ((c g).coeff 0 ^ p ^ (n - 1))) X)) =
      (iterateFrobenius S p (n - 1)).comp (WittVector.constantCoeff.comp
        (aux_sym_416 (fun g => WittVector.map (algebraMap (aux_sym_7932 p) S) (c g)) T)) := by
    refine ringHom_ext (fun r => by simp) fun l => ?_
    cases l with
    | inl g => simp [aux_sym_416, iterateFrobenius_def, WittVector.map_coeff]
    | inr l => simp [aux_sym_416, iterateFrobenius_def]
  have := DFunLike.congr_fun key 𝓜.dl
  rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, iterateFrobenius_def] at this
  exact this

end Discriminant

section AuxNs5739
variable {p : ℕ} [Fact p.Prime] {γ Φ η ψ ζ : Type} [Fintype η] {s : ℕ} {𝓜 : aux_sym_8528.AuxNs6735 γ s
    Φ Unit}
  {𝒞 : AuxNs471 Φ η ψ ζ} {n : ℕ} {c : γ → WittVector p (aux_sym_7932 p)}

omit [Fact p.Prime] in
private theorem le_of_finset_lem_5 {J : aux_sym_87 fun _ : Fin s => n}
    {q : (aux_sym_87 fun _ : Fin s => n) × (aux_sym_87 fun _ : Fin s => n)} (hq : q ∈
        Finset.HasAntidiagonal.antidiagonal J) : aux_sym_377 p 1 q.1 ≤ aux_sym_377 p 1 J ∧ aux_sym_377 p 1 q.2 ≤ aux_sym_377 p 1 J
        := by
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  rw [← hq, aux_eq_lem_12342]
  exact ⟨le_add_of_nonneg_right (aux_le_lem_9177 _), le_add_of_nonneg_left (aux_le_lem_9177 _)⟩

private theorem of_mvpoly_sum_lem {Y : Type} [Fintype Y] {b D e : ℕ} (A : Y →
    aux_sym_8528.auxDef_4972 (aux_sym_7932 p) n (Fin
    s))
    (P : Y → aux_sym_8528.auxDef_4972 (aux_sym_7932 p) n Φ) (h : MvPolynomial (Fin s) (aux_sym_7932 p)) (h0 : h ≠ 0) (aux_sym_8921
        : h.totalDegree ≤
        e)
    (hA : ∀ y, A y ∈ submoduleDef_45 p _ _ 1 e) (hP : ∀ y, AuxNs6166 𝓜 𝒞 p n c b D e (P y))
    (aux_sym_1515 : ∀ (S : Type) [CommRing S] [Algebra (aux_sym_7932 p) S] T Θ (v : aux_sym_3628 p Φ S), AuxNs2342 𝓜 p c T Θ v
        →
      ev (aux_sym_7932 p) _ T (aux_sym_2528 p (fun _ : Fin s => n) _ h) = ∑ y, ev (aux_sym_7932 p) _ T (A y) * ev (aux_sym_7932 p) _ v (P
          y)) :
    mvpolySumDef_8 𝓜 𝒞 p n c b D e := by
  let aux_sym_7699 := Fintype.equivFin Y
  refine ⟨Fintype.card Y, fun i => A (aux_sym_7699.symm i), fun i => P (aux_sym_7699.symm i), h, h0, aux_sym_8921,
    fun i => ⟨hA _, hP _⟩, ?_⟩
  intro S _ _ T Θ v aux_sym_2202
  rw [aux_sym_1515 S T Θ v aux_sym_2202]
  exact (Equiv.sum_comp aux_sym_7699.symm fun y => ev (aux_sym_7932 p) _ T (A y) * ev (aux_sym_7932 p) _ v (P y)).symm

end AuxNs5739

theorem aux_lem_16683 : auxDef_6049 := by
  intro h_step_17529 a G G' h_step_49494 hJC h_step_20789 hST h_step_11403 γ Φ η ψ ζ _ _ _ _ s 𝓜 I 𝒞 n g hV hn hns
  have hG := h_step_49494.1
  obtain ⟨hH, ⟨a₁, a₂, f₁, f₂, hΘ⟩, hB⟩ := id hV
  obtain ⟨D', hD', h_step_3364⟩ := hST γ Φ s 𝓜 I n (2 * (s + 1) * n) g hV hn
  have hgt : g + n + 2 * (s + 1) * n ≤ G g := by
    have h4 := aux_le_lem_2566 hG g
    have h1 : n ≤ a + g + 2 := by omega
    have h2 : s + 1 ≤ a + g + 2 := by omega
    have h3 : g ≤ a + g + 2 := by omega
    have h5 : 2 ≤ a + g + 2 := by omega
    have aux_sym_10106 : 2 * (s + 1) * n ≤ 2 * ((a + g + 2) * (a + g + 2)) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul h2 h1)
    have h7 : 2 * (a + g + 2) ≤ (a + g + 2) * (a + g + 2) := Nat.mul_le_mul_right _ h5
    have h_step_21241 : 4 * ((a + g + 2) * (a + g + 2)) ≤ (a + g + 2) ^ 4 := by
      rw [show (a + g + 2) ^ 4 = ((a + g + 2) * (a + g + 2)) * ((a + g + 2) * (a + g + 2)) by ring]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h5 h5)
    omega
  have h_step_55003 : D' ≤ G^[2] g := hD'.trans (hG.1 hgt)
  have hg2 : 2 * g + g ≤ G^[2] g := by
    have := aux_le_lem_4812 hG g
    have := aux_le_lem_11 hG (i := 1) (j := 2) (x := g) (u := G g) le_rfl (by norm_num)
    nlinarith
  refine ⟨2 * g + D' + g, ?_, ?_⟩
  · have h := aux_le_lem_9459 hG hg2 h_step_55003
    have h_step_256 := aux_le_lem_11 hG h (by norm_num : 2 + 1 ≤ 9)
    have := h_step_49494.2 g
    omega
  intro b p _ hp c hc h_step_39906
  have hx0 : g ≤ G^[0] (g + b) := by simp
  have aux_sym_989 : b ≤ G^[0] (g + b) := by simp
  have hg₁ : b * g + 2 * g ≤ G^[1] (g + b) := by
    have := aux_le_lem_7225 hG (le_refl (g + b)) (le_refl (g + b))
    simp only [Function.iterate_one]
    nlinarith
  have h_step_35149 : G (b * g + 2 * g) ≤ G^[2] (g + b) := aux_le_lem_1543 hG hg₁
  have h_step_12819 : D' ≤ G^[2] (g + b) := h_step_55003.trans (aux_le_lem_5421 hG le_rfl (by omega))
  have hg₂ : G (b * g + 2 * g) + D' ≤ G^[3] (g + b) := aux_le_lem_9459 hG h_step_35149 h_step_12819
  have hgx : ∀ i, g ≤ G^[i] (g + b) := fun i => (by omega : g ≤ g + b).trans (aux_le_lem_7639 hG i
      _)
  have hfin : ∀ u, u ≤ G^[9] (g + b) → u ≤ G' (g + b) := fun u hu => hu.trans (h_step_49494.2 _)
  obtain ⟨P, hPdeg, h_step_12843, h_step_49448⟩ := h_step_17529 γ Φ η ψ ζ s 𝓜 I 𝒞 n g g b hV hn p c hc h_step_39906
  have h_step_34859 : g ≤ b * g + 2 * g := by nlinarith
  obtain ⟨N, h_step_52726, P', h_step_12223, aux_sym_6804, h_step_208⟩ :=
    h_step_20789 γ Φ s 𝓜 I n (b * g + 2 * g) (of_mvpoly_ideal_lem_34 hV h_step_34859) hn (by omega) p c hc P hPdeg h_step_12843
  obtain ⟨e₁, he₁, h_step_36959⟩ := h_step_11403 s n (G (b * g + 2 * g)) (by omega) hn
  have h_step_53043 : e₁ ≤ G^[3] (g + b) := he₁.trans (aux_le_lem_1543 hG h_step_35149)
  have hpe : e₁ < p := (hfin _ (aux_le_lem_11 hG h_step_53043 (by norm_num))).trans_lt hp
  obtain ⟨m, J, A, h, aux_sym_8602, h_step_43335, h_step_36098, h_step_46070⟩ := h_step_36959 p hpe (aux_sym_7932 p) N aux_sym_6804 h_step_52726
  obtain ⟨Δ, hΔ⟩ := h_step_3364 p c hc
  have h_step_31589 : g ≤ G (b * g + 2 * g) + D' := by
    have h1 : b * g + 2 * g ≤ G (b * g + 2 * g) := by
      have := aux_le_lem_4812 hG (b * g + 2 * g); nlinarith
    omega
  obtain ⟨E, hE, h_step_28508⟩ := hJC γ Φ s 𝓜 I n (G (b * g + 2 * g) + D') (of_mvpoly_ideal_lem_34 hV h_step_31589) hn (by
      omega)
  choose! B h_step_18310 h_step_35105 using h_step_28508 p c hc
  have h_step_9502 : E ≤ G^[4] (g + b) := hE.trans (aux_le_lem_1543 hG hg₂)
  have h_step_53399 : 𝓜.W.natDegree ≤ g := hB.2.2.1.1
  let aux_sym_8820 : aux_sym_8528.auxDef_4972 (aux_sym_7932 p) n Φ := X (auxDef_8091 hn a₁) - X (auxDef_8091 hn a₂)
  by_cases hδ : wittMvpolyCoeffDef_3 𝓜 c (p ^ (n - 1)) = 0
  ·
    refine ⟨0, Fin.elim0, Fin.elim0, 1, one_ne_zero, by simp, fun i => i.elim0, ?_⟩
    intro S _ _ T Θ v aux_sym_2202
    rcases subsingleton_or_nontrivial S with hS | hS
    · exact Subsingleton.elim _ _
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (aux_sym_7932 p) S).injective p
    exfalso
    have hu : IsUnit ((aux_sym_416
        (fun g => WittVector.map (algebraMap (aux_sym_7932 p) S) (c g)) T 𝓜.dl).coeff
        0 ^
        p ^ (n - 1)) := (aux_sym_2202.1.map WittVector.constantCoeff).pow _
    rw [← witt_alg_hom_lem_4 hn 𝓜 c T, hδ, map_zero, map_zero] at hu
    exact not_isUnit_zero hu
  refine of_mvpoly_sum_lem (Y := Σ i : Fin m, {q // q ∈ Finset.HasAntidiagonal.antidiagonal (J
      i)} ×
      Fin 𝓜.W.natDegree) (fun y => A y.1 * B (Δ y.2.1.1.2 P') y.2.2) (fun y => Δ y.2.1.1.1 P * aux_sym_8820
          ^ (y.2.2 : ℕ))
    (h * wittMvpolyCoeffDef_3 𝓜 c (p ^ (n - 1)) ^ E) (mul_ne_zero aux_sym_8602 (pow_ne_zero _ hδ)) ?_ ?_ ?_ ?_
  ·
    refine (totalDegree_mul _ _).trans ((add_le_add h_step_43335 ((totalDegree_pow _ _).trans
      (Nat.mul_le_mul_left _ ((mvpoly_le_of_witt_lem_2 𝓜 c _).trans hB.2.1.1)))).trans (hfin _ ?_))
    have h5 := aux_le_lem_5201 hG h_step_9502 (hgx 4)
    have aux_sym_10106 := aux_le_lem_9459 hG (aux_le_lem_11 hG h_step_53043 (by norm_num : 3 ≤ 5)) h5
    exact aux_le_lem_11 hG aux_sym_10106 (by norm_num)
  ·
    intro y
    have hq := le_of_finset_lem_5 (p := p) y.2.1.2
    have hmem := (hΔ _ (hq.2.trans (h_step_46070 y.1).1)).1 _ P' h_step_12223
    refine aux_mem_lem_262 (aux_mem_lem_490 (h_step_46070 y.1).2 (h_step_18310 _ hmem y.2.2)) ?_
    have h4 := aux_le_lem_1543 hG hg₂
    have h5 := aux_le_lem_9459 hG (aux_le_lem_11 hG h_step_53043 (by norm_num : 3 ≤ 4)) h4
    exact_mod_cast hfin _ (aux_le_lem_11 hG h5 (by norm_num))
  ·
    intro y
    have hq := le_of_finset_lem_5 (p := p) y.2.1.2
    have h1 := (hΔ _ (hq.1.trans (h_step_46070 y.1).1)).2.1 η ψ ζ 𝒞 b (2 * g) (b * g + 2 * g) P h_step_49448
    have h2 := aux_lem_23030 hn hH hc h1 a₁ a₂ (i := y.2.2) (r := g) (y.2.2.2.le.trans h_step_53399)
    refine aux_lem_11603 h2 (hfin _ ?_)
    have h3 := aux_le_lem_9459 hG (aux_le_lem_11 hG hg₁ (by norm_num : 1 ≤ 2)) h_step_12819
    have h4 := aux_le_lem_9459 hG h3 (hgx 3)
    exact aux_le_lem_11 hG h4 (by norm_num)
  ·
    intro S _ _ T Θ v aux_sym_2202
    rcases subsingleton_or_nontrivial S with hS | hS
    · exact Subsingleton.elim _ _
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (aux_sym_7932 p) S).injective p
    have h_step_42604 : Θ.coeff 0 = ev (aux_sym_7932 p) _ v aux_sym_8820 := by
      have hd := (hΘ (WittVector p S) _ T Θ v (of_mvpoly_ideal_lem_42 hc S) aux_sym_2202.1 aux_sym_2202.2.1 aux_sym_2202.2.2).1
      rw [← hd, map_sub, aux_lem_23598, aux_lem_23598]
      change WittVector.constantCoeff (v a₁ - v a₂) =
        WittVector.constantCoeff (v a₁) - WittVector.constantCoeff (v a₂)
      exact map_sub _ _ _
    rw [map_mul, map_mul, map_pow, map_pow, witt_alg_hom_lem_4 hn 𝓜 c T, h_step_36098, map_sum, Finset.sum_mul,
      Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, (hΔ (J i) (h_step_46070 i).1).2.2 N P P' h_step_208 S T Θ v aux_sym_2202, Fintype.sum_prod_type,
      ← Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal (J i)), Finset.mul_sum,
          Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hq := le_of_finset_lem_5 (p := p) q.2
    have h_step_28211 := h_step_35105 _ ((hΔ _ (hq.2.trans (h_step_46070 i).1)).1 _ P' h_step_12223) S T Θ v aux_sym_2202
    calc _ = ev (aux_sym_7932 p) _ T (A i) * ev (aux_sym_7932 p) _ v (Δ q.1.1 P) *
          ((aux_sym_416
              (fun g => WittVector.map (algebraMap (aux_sym_7932 p) S) (c g)) T 𝓜.dl).coeff 0 ^ (E * p
              ^ (n - 1)) *
            ev (aux_sym_7932 p) _ v (Δ q.1.2 P')) := by
          rw [← pow_mul, Nat.mul_comm (p ^ (n - 1)) E]
          ring
      _ = _ := by
          rw [h_step_28211, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_mul, map_mul, map_pow, h_step_42604]
          ring

end aux_sym_4781.aux_sym_9190.AuxNs896
