import Proofs.WittVector.WittMvpolyMatrix91

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536)

section Helpers
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private theorem witt_eq_of_coeff_lem_14 {R : Type} [CommRing R] {n : ℕ} {a b : WittVector p R}
    (h : ∀ j < n, a.coeff j = b.coeff j) :
    WittVector.truncate n a = WittVector.truncate n b := by
  ext i
  simp only [WittVector.coeff_truncate]
  exact h i i.2

omit [Fact p.Prime] in
private theorem coeff_lem_44 {S ι : Type} [CommRing S] (l : ι) {j : ℕ} (hj : j < m + 1) :
    (aux_sym_3790 p (fun _ : ι => m + 1) S l).coeff j = X (⟨(l, j), hj⟩ : aux_sym_384 fun _ : ι => m + 1) := by
  simp only [aux_sym_3790, WittVector.coeff_mk, hj, ↓reduceDIte]
  rfl

omit [Fact p.Prime] in
private theorem aux_lem_6943 {K S ι : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ}
    (z : aux_sym_3628 p ι S) (c : K) : ev K dep z (C c) = algebraMap K S c := by
  simp [ev]

private theorem eq_of_witt_matrix_lem_2 {K S S' ι κ : Type} [Field K] [CommRing S] [Algebra K S]
    [CommRing S'] [Algebra K S'] [Fintype κ]
    (F : (AuxStruct4 S fun _ : κ => m + 1) →ₐ[K] AuxStruct4 S' fun _ : κ => m + 1) (f : S → S')
    (hC : ∀ s, F (C s) = C (f s)) (hX : ∀ v, F (X v) = X v)
    {x : aux_sym_3628 p ι S} {ν : Matrix ι κ (WittVector p S)} {x' : aux_sym_3628 p ι S'}
    {ν' : Matrix ι κ (WittVector p S')}
    (hx : ∀ l, ∀ j < m + 1, f ((x l).coeff j) = (x' l).coeff j)
    (hν : ∀ l k, ∀ j < m + 1, f ((ν l k).coeff j) = (ν' l k).coeff j) (Q : AuxNs536 K (m + 1) ι) :
    F (aux_sym_6637 p m x ν Q) = aux_sym_6637 p m x' ν' Q := by
  unfold aux_sym_6637
  rw [aux_eq_lem_16167]
  refine DFunLike.congr_fun (aux_eq_lem_8218 fun l => ?_) Q
  simp only [aux_sym_3628.map, map_add, map_sum, map_mul]
  congr 1
  · exact witt_eq_of_coeff_lem_14 fun j hj => by simp [WittVector.map_coeff, hC, hx l j hj]
  · refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    · exact witt_eq_of_coeff_lem_14 fun j hj => by simp [WittVector.map_coeff, hC, hν l k j hj]
    · exact witt_eq_of_coeff_lem_14 fun j hj => by
        rw [WittVector.map_coeff, coeff_lem_44 _ hj, coeff_lem_44 _ hj]; exact hX _

private theorem aux_lem_12284 {K S S' ι : Type} [Field K] [CommRing S] [Algebra K S] [CommRing S']
    [Algebra K S'] (F : (AuxStruct4 S fun _ : ι => m + 1) →ₐ[K] AuxStruct4 S' fun _ : ι => m + 1) (f : S → S')
    (hC : ∀ s, F (C s) = C (f s)) (hX : ∀ v, F (X v) = X v) {x : aux_sym_3628 p ι S} {x' : aux_sym_3628 p ι S'}
    (hx : ∀ l, ∀ j < m + 1, f ((x l).coeff j) = (x' l).coeff j) (Q : AuxNs536 K (m + 1) ι) :
    F (shift p m x Q) = shift p m x' Q := by
  unfold shift
  rw [aux_eq_lem_16167]
  refine DFunLike.congr_fun (aux_eq_lem_8218 fun l => ?_) Q
  simp only [aux_sym_3628.map, Pi.add_apply, map_add]
  congr 1
  · exact witt_eq_of_coeff_lem_14 fun j hj => by simp [WittVector.map_coeff, hC, hx l j hj]
  · exact witt_eq_of_coeff_lem_14 fun j hj => by
      rw [WittVector.map_coeff, coeff_lem_44 _ hj, coeff_lem_44 _ hj]; exact hX _

private theorem aux_lem_10760 {K S ι : Type} [Field K] [CommRing S] [Algebra K S] (x : aux_sym_3628 p ι S)
    (Q : AuxNs536 K (m + 1) ι) (I : aux_sym_87 fun _ : ι => m + 1) :
    (shift p m x Q).coeff I = ev K _ x (D p K I Q) := by
  have h := aux_lem_12284 (mapAlgHom (ev K (fun _ : ι => m + 1) x)) (ev K _ x)
    (fun s => by simp [mapAlgHom_apply]) (fun v => by simp [mapAlgHom_apply])
    (x := aux_sym_3790 p _ K) (x' := x) (fun l j hj => by rw [coeff_lem_44 _ hj]; exact aux_lem_23598 (K := K) x _) Q
  rw [← h, aux_eq_lem_4613, mapAlgHom_apply, coeff_map]
  rfl

omit [Fact p.Prime] in
private theorem sum_eq_lem_609 {ι : Type} [Fintype ι] [DecidableEq ι] (a : aux_sym_87 fun _ : ι => m + 1) :
    ∑ l, aux_sym_8248 p a l = Finsupp.weight (fun v : aux_sym_384 fun _ : ι => m + 1 => p ^ v.1.2) a := by
  simp only [aux_sym_8248, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp

private theorem aux_lem_15331 {ι : Type} (a : aux_sym_87 fun _ : ι => m + 1) :
    aux_sym_377 p (1 : ι → ℝ) a =
      (Finsupp.weight (fun v : aux_sym_384 fun _ : ι => m + 1 => p ^ v.1.2) a : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [aux_sym_377, aux_sym_3308, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pow_succ, pow_succ]
  field_simp

end Helpers

section AuxNs4590
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {ι κ : Type} [DecidableEq κ] (k : κ)

private def auxDef_3896 (v : aux_sym_384 fun _ : ι × κ => m + 1) : aux_sym_384 fun _ : ι => m + 1 :=
  ⟨(v.1.1.1, v.1.2), v.2⟩

private def finsuppDef_14 (b : aux_sym_87 fun _ : ι × κ => m + 1) : aux_sym_87 fun _ : ι => m + 1 :=
  Finsupp.mapDomain auxDef_3896 (b.filter fun v => v.1.1.2 = k)

private def auxDef_5016 (b : aux_sym_87 fun _ : ι × κ => m + 1) : aux_sym_87 fun _ : ι × κ => m + 1 :=
  b.filter fun v => ¬ v.1.1.2 = k

omit [Fact p.Prime] in
private theorem finsupp_lem_26 (w : ℕ → ℕ) (b : aux_sym_87 fun _ : ι × κ => m + 1) :
    Finsupp.weight (fun v : aux_sym_384 fun _ : ι => m + 1 => w v.1.2) (finsuppDef_14 k b) +
      Finsupp.weight (fun v : aux_sym_384 fun _ : ι × κ => m + 1 => w v.1.2) (auxDef_5016 k b) =
    Finsupp.weight (fun v : aux_sym_384 fun _ : ι × κ => m + 1 => w v.1.2) b := by
  have h1 : Finsupp.weight (fun v : aux_sym_384 fun _ : ι => m + 1 => w v.1.2) (finsuppDef_14 k b) =
      Finsupp.weight (fun v : aux_sym_384 fun _ : ι × κ => m + 1 => w v.1.2)
        (b.filter fun v => v.1.1.2 = k) := by
    simp only [finsuppDef_14, Finsupp.weight_apply]
    rw [Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul])]
    rfl
  rw [h1, auxDef_5016, ← map_add, Finsupp.filter_add_filter_not]

omit [Fact p.Prime] in
private theorem finsupp_eq_lem_13 (v : aux_sym_384 fun _ : ι × κ => m + 1) (n : ℕ) :
    finsuppDef_14 k (Finsupp.single v n) =
      if v.1.1.2 = k then Finsupp.single (auxDef_3896 v) n else 0 := by
  split_ifs with h
  · rw [finsuppDef_14, Finsupp.filter_single_of_pos
      (p := fun v : aux_sym_384 fun _ : ι × κ => m + 1 => v.1.1.2 = k) h, Finsupp.mapDomain_single]
  · rw [finsuppDef_14, Finsupp.filter_single_of_neg
      (p := fun v : aux_sym_384 fun _ : ι × κ => m + 1 => v.1.1.2 = k) h, Finsupp.mapDomain_zero]

omit [Fact p.Prime] in
private theorem finsupp_eq_lem_83 (v : aux_sym_384 fun _ : ι × κ => m + 1) (n : ℕ) :
    auxDef_5016 k (Finsupp.single v n) = if v.1.1.2 = k then 0 else Finsupp.single v n := by
  split_ifs with h
  · exact Finsupp.filter_single_of_neg
      (p := fun v : aux_sym_384 fun _ : ι × κ => m + 1 => ¬ v.1.1.2 = k) (not_not.2 h)
  · exact Finsupp.filter_single_of_pos
      (p := fun v : aux_sym_384 fun _ : ι × κ => m + 1 => ¬ v.1.1.2 = k) h

omit [Fact p.Prime] in
private theorem aux_eq_lem_4784 (b b' : aux_sym_87 fun _ : ι × κ => m + 1) :
    finsuppDef_14 k (b + b') = finsuppDef_14 k b + finsuppDef_14 k b' := by
  rw [finsuppDef_14, finsuppDef_14, finsuppDef_14, Finsupp.filter_add, Finsupp.mapDomain_add]

omit [Fact p.Prime] in
private theorem aux_eq_lem_11347 (b b' : aux_sym_87 fun _ : ι × κ => m + 1) :
    auxDef_5016 k (b + b') = auxDef_5016 k b + auxDef_5016 k b' :=
  Finsupp.filter_add

private theorem aux_lem_29723 {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (z : aux_sym_3628 p (ι × κ) (AuxStruct4 (AuxStruct4 S fun _ : ι × κ => m + 1) fun _ : ι => m + 1))
    (hz : ∀ v : aux_sym_384 fun _ : ι × κ => m + 1, (z v.1.1).coeff v.1.2 =
      if v.1.1.2 = k then X (auxDef_3896 v) else C (X v))
    (b : aux_sym_87 fun _ : ι × κ => m + 1) (c : K) :
    ev K _ z (monomial b c) =
      monomial (finsuppDef_14 k b) (monomial (auxDef_5016 k b) (algebraMap K S c)) := by
  have aux_sym_8200 : b.prod (fun v n => ((z v.1.1).coeff v.1.2) ^ n) =
      monomial (finsuppDef_14 k b) (monomial (auxDef_5016 k b) (1 : S)) := by
    induction b using Finsupp.induction with
    | zero =>
      simp only [Finsupp.prod_zero_index, finsuppDef_14, auxDef_5016, Finsupp.filter_zero,
        Finsupp.mapDomain_zero, ← C_apply, map_one]
    | single_add v n b aux_sym_6589 hn ih =>
      rw [Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]),
        Finsupp.prod_single_index (by simp), ih, hz, aux_eq_lem_4784, aux_eq_lem_11347,
        finsupp_eq_lem_13, finsupp_eq_lem_83]
      by_cases h : v.1.1.2 = k
      · simp only [h, ↓reduceIte]
        rw [X_pow_eq_monomial, monomial_mul_monomial, zero_add,
          one_mul]
      · simp only [h, ↓reduceIte]
        rw [← C_pow, X_pow_eq_monomial, C_mul_monomial,
          monomial_mul_monomial, zero_add, one_mul]
  simp only [ev, aeval_monomial]
  rw [aux_sym_8200, MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_apply, C_mul_monomial,
    C_mul_monomial, mul_one]

end AuxNs4590

section auxDef_10291
variable {S σ τ α β : Type} [CommRing S]

omit [CommRing S] in
private theorem coeff_iff_of_mvpoly_submodule_lem {K : Type} [Field K] [CommRing S] [Algebra K S] {𝔅 : Submodule K S}
    {f : MvPolynomial σ S} : f ∈ mvpolySubmoduleCoeffDef_3 𝔅 ↔ ∀ b, f.coeff b ∈ 𝔅 :=
  Iff.rfl

private theorem of_coeff_lem_10 (T : Finset α) (U : α → Finset β)
    (g : α → β → σ →₀ ℕ) (h : α → β → τ →₀ ℕ) (r : α → β → S) {a : σ →₀ ℕ} {b : τ →₀ ℕ}
    (aux_sym_8036 : ((∑ i ∈ T, ∑ j ∈ U i, monomial (g i j) (monomial (h i j) (r i j)) :
      MvPolynomial σ (MvPolynomial τ S)).coeff a).coeff b ≠ 0) :
    ∃ i ∈ T, ∃ j ∈ U i, g i j = a ∧ h i j = b ∧ r i j ≠ 0 := by
  by_contra hc
  push_neg at hc
  apply aux_sym_8036
  simp only [coeff_sum]
  refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
  classical
  rw [coeff_monomial]
  split_ifs with h1
  · rw [coeff_monomial]
    split_ifs with h2
    · exact hc i hi j hj h1 h2
    · rfl
  · simp

private theorem eq_of_mvpoly_submodule_lem {K : Type} [Field K] [Algebra K S]
    (𝔅 : Submodule K S) (T : Finset α) (U : α → Finset β) (g : α → β → σ →₀ ℕ)
    (h : α → β → τ →₀ ℕ) (r : α → β → S) {a : σ →₀ ℕ}
    (hn : (∑ i ∈ T, ∑ j ∈ U i, monomial (g i j) (monomial (h i j) (r i j)) :
      MvPolynomial σ (MvPolynomial τ S)).coeff a ∉ mvpolySubmoduleCoeffDef_3 𝔅) :
    ∃ i ∈ T, ∃ j ∈ U i, g i j = a ∧ r i j ∉ 𝔅 := by
  by_contra hc
  push_neg at hc
  apply hn
  rw [coeff_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [coeff_sum]
  refine Submodule.sum_mem _ fun j hj => ?_
  rw [coeff_iff_of_mvpoly_submodule_lem]
  intro b
  classical
  rw [coeff_monomial]
  split_ifs with h1
  · rw [coeff_monomial]
    split_ifs with h2
    · exact hc i hi j hj h1
    · exact 𝔅.zero_mem
  · simpa using 𝔅.zero_mem

end auxDef_10291

section AuxNs4317
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private theorem finsupp_le_of_coeff_lem_2 {K S ι : Type} [Field K] [CommRing S] [Algebra K S]
    [Fintype ι] {d : ℕ} {Q : AuxNs536 K (m + 1) ι} (hQ : Q ∈ submoduleDef_45 p _ K 1 d) (x : aux_sym_3628 p ι S)
    {I : aux_sym_87 fun _ : ι => m + 1} (h : (shift p m x Q).coeff I ≠ 0) :
    Finsupp.weight (fun v : aux_sym_384 fun _ : ι => m + 1 => p ^ v.1.2) I ≤ d * p ^ m := by
  classical
  rw [aux_lem_10760] at h
  have hD : D p K I Q ≠ 0 := fun h0 => h (by rw [h0, map_zero])
  obtain ⟨a, ha⟩ := ne_zero_iff.1 hD
  obtain ⟨b, hb, h_step_50472⟩ := aux_eq_lem_3130 (mem_support_iff.2 ha)
  have aux_sym_8921 := aux_sym_6919.1 hQ b hb
  have hp : (0 : ℝ) < (p : ℝ) ^ m := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  rw [aux_lem_15331, div_le_iff₀ hp] at aux_sym_8921
  have h1 : Finsupp.weight (fun v : aux_sym_384 fun _ : ι => m + 1 => p ^ v.1.2) I ≤
      Finsupp.weight (fun v : aux_sym_384 fun _ : ι => m + 1 => p ^ v.1.2) b := by
    rw [← sum_eq_lem_609, ← sum_eq_lem_609, h_step_50472]
    exact Finset.sum_le_sum fun l _ => by rw [Pi.add_apply]; exact Nat.le_add_left _ _
  have h2 : Finsupp.weight (fun v : aux_sym_384 fun _ : ι => m + 1 => p ^ v.1.2) b ≤ d * p ^ m := by
    exact_mod_cast aux_sym_8921
  exact h1.trans h2

variable {K S ι κ : Type} [Field K] [CommRing S] [Algebra K S] [Fintype κ] [DecidableEq κ]

private theorem coeff_eq_of_witt_matrix_lem {R : Type} [CommRing R] (k : κ)
    (ν : Matrix ι κ (WittVector p R)) (l : ι) {j : ℕ} (hj : j < m + 1) :
    (wittMatrixDef_3 p m 0 k ν l k).coeff j = X (⟨(l, j), hj⟩ : aux_sym_384 fun _ : ι => m + 1) := by
  simp only [wittMatrixDef_3, ↓reduceIte, Pi.zero_apply, Nat.cast_zero, zero_add]
  exact coeff_lem_44 l hj

private theorem coeff_eq_of_witt_matrix_lem_3 (Q : AuxNs536 K (m + 1) ι) (x : aux_sym_3628 p ι S) (I : aux_sym_87 fun _ : κ => m + 1)
    (k : κ) (ν : Matrix ι κ (WittVector p S)) :
    (aux_sym_6637 p m x ν Q).coeff I = ev S _ (fun l => ν l k)
      (((aux_sym_6637 p m (aux_sym_3628.map C (aux_sym_3628.map C x)) (wittMatrixDef_3 p m 0 k (wittMatrixDef_2 p m S ι κ))
        Q).coeff I).map (ev S _ fun q : ι × κ => ν q.1 q.2).toRingHom) := by
  set φ := ev S (fun _ : ι × κ => m + 1) (fun q : ι × κ => ν q.1 q.2) with hφ
  set ψ := ev S (fun _ : ι => m + 1) (fun l => ν l k) with hψ
  set ν₁ : Matrix ι κ (WittVector p (AuxStruct4 S fun _ : ι => m + 1)) :=
    fun l k' => if k' = k then aux_sym_3790 p _ S l else WittVector.map C (ν l k') with hν₁
  have hx1 : ∀ l, ∀ j < m + 1, mapAlgHom (φ.restrictScalars K)
      ((aux_sym_3628.map (C : (AuxStruct4 S fun _ : ι × κ => m + 1) →+*
          AuxStruct4 (AuxStruct4 S fun _ : ι × κ => m + 1) fun _ : ι => m + 1)
        (aux_sym_3628.map (C : S →+* AuxStruct4 S fun _ : ι × κ => m + 1) x) l).coeff j) =
      (aux_sym_3628.map (C : S →+* AuxStruct4 S fun _ : ι => m + 1) x l).coeff j := by
    intro l j hj
    simp [aux_sym_3628.map, WittVector.map_coeff, mapAlgHom_apply, hφ, aux_lem_6943]
  have h_step_31800 : ∀ l k', ∀ j < m + 1, mapAlgHom (φ.restrictScalars K)
      ((wittMatrixDef_3 p m 0 k (wittMatrixDef_2 p m S ι κ) l k').coeff j) = (ν₁ l k').coeff j := by
    intro l k' j hj
    by_cases h : k' = k
    · subst h
      have e : ν₁ l k' = aux_sym_3790 p _ S l := by simp [hν₁]
      rw [coeff_eq_of_witt_matrix_lem _ _ l hj, e, coeff_lem_44 _ hj]
      exact MvPolynomial.map_X _ _
    · simp only [wittMatrixDef_3, wittMatrixDef_2, hν₁, h, ↓reduceIte, WittVector.map_coeff,
        coeff_lem_44 _ hj]
      refine (MvPolynomial.map_C _ _).trans (congrArg C ?_)
      exact aux_lem_23598 (K := S) (fun q : ι × κ => ν q.1 q.2) _
  have h1 := eq_of_witt_matrix_lem_2 (mapAlgHom (mapAlgHom (φ.restrictScalars K)))
    (mapAlgHom (φ.restrictScalars K)) (fun s => by simp [mapAlgHom_apply])
    (fun v => by simp [mapAlgHom_apply]) hx1 h_step_31800 Q
  have hx2 : ∀ l, ∀ j < m + 1, (ψ.restrictScalars K) ((aux_sym_3628.map C x l).coeff j) = (x l).coeff j := by
    intro l j hj
    simp [aux_sym_3628.map, WittVector.map_coeff, hψ, aux_lem_6943]
  have h_step_38248 : ∀ l k', ∀ j < m + 1, (ψ.restrictScalars K) ((ν₁ l k').coeff j) = (ν l k').coeff j := by
    intro l k' j hj
    by_cases h : k' = k
    · subst h
      simp only [hν₁, ↓reduceIte, coeff_lem_44 _ hj, AlgHom.coe_restrictScalars', hψ]
      exact aux_lem_23598 (K := S) (fun l => ν l k') _
    · simp [hν₁, h, WittVector.map_coeff, hψ, aux_lem_6943]
  have h2 := eq_of_witt_matrix_lem_2 (mapAlgHom (ψ.restrictScalars K)) (ψ.restrictScalars K)
    (fun s => by simp [mapAlgHom_apply]) (fun v => by simp [mapAlgHom_apply]) hx2 h_step_38248 Q
  have e1 : ((aux_sym_6637 p m (aux_sym_3628.map C (aux_sym_3628.map C x)) (wittMatrixDef_3 p m 0 k (wittMatrixDef_2 p m S ι κ))
      Q).coeff I).map φ.toRingHom = (aux_sym_6637 p m (aux_sym_3628.map C x) ν₁ Q).coeff I := by
    rw [← h1, mapAlgHom_apply, coeff_map]
    rfl
  have e2 : ψ ((aux_sym_6637 p m (aux_sym_3628.map C x) ν₁ Q).coeff I) = (aux_sym_6637 p m x ν Q).coeff I := by
    rw [← h2, mapAlgHom_apply, coeff_map]
    rfl
  rw [e1, e2]

end AuxNs4317

section Top
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

omit [Fact p.Prime] in
private theorem finsupp_of_sum_lem {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {b : aux_sym_87 fun _ : ι × κ => m + 1} {I' : aux_sym_87 fun _ : ι => m + 1}
    (h : ∀ i, ∑ k, aux_sym_8248 p b (i, k) = aux_sym_8248 p I' i) :
    Finsupp.weight (fun v : aux_sym_384 fun _ : ι × κ => m + 1 => p ^ v.1.2) b =
      Finsupp.weight (fun v : aux_sym_384 fun _ : ι => m + 1 => p ^ v.1.2) I' := by
  rw [← sum_eq_lem_609, ← sum_eq_lem_609, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => h i

theorem aux_lem_9912 : wittMatrixSubmoduleDef := by
  intro h_step_15425 p _ m Γ θ d K S ι κ _ _ _ _ _ _ _ Q x 𝔅 I k hΓ hQ h_step_16022 hI
  classical
  set x' : aux_sym_3628 p ι (AuxStruct4 (AuxStruct4 S fun _ : ι × κ => m + 1) fun _ : ι => m + 1) :=
    aux_sym_3628.map C (aux_sym_3628.map C x) with hx'
  refine ⟨(aux_sym_6637 p m x' (wittMatrixDef_3 p m 0 k (wittMatrixDef_2 p m S ι κ)) Q).coeff I,
    fun ν => coeff_eq_of_witt_matrix_lem_3 Q x I k ν, fun b => ?_, ?_⟩
  · set f := ev (AuxStruct4 S fun _ : ι × κ => m + 1) (fun _ : ι => m + 1) (fun l =>
      ((b l : ℕ) : WittVector p (AuxStruct4 (AuxStruct4 S fun _ : ι × κ => m + 1) fun _ : ι => m + 1)) +
        aux_sym_3790 p _ _ l) with hf
    have hx : ∀ l, ∀ j < m + 1, (f.restrictScalars K) ((x' l).coeff j) = (x' l).coeff j := by
      intro l j hj
      simp [hx', aux_sym_3628.map, WittVector.map_coeff, hf, aux_lem_6943]
    have hν : ∀ l k', ∀ j < m + 1,
        (f.restrictScalars K) ((wittMatrixDef_3 p m 0 k (wittMatrixDef_2 p m S ι κ) l k').coeff j) =
          (wittMatrixDef_3 p m b k (wittMatrixDef_2 p m S ι κ) l k').coeff j := by
      intro l k' j hj
      by_cases h : k' = k
      · subst h
        rw [coeff_eq_of_witt_matrix_lem _ _ l hj, AlgHom.coe_restrictScalars', hf]
        refine (MvPolynomial.aeval_X _ _).trans ?_
        simp [wittMatrixDef_3]
      · simp [wittMatrixDef_3, h, WittVector.map_coeff, hf, aux_lem_6943]
    have h := eq_of_witt_matrix_lem_2 (mapAlgHom (f.restrictScalars K)) (f.restrictScalars K)
      (fun s => by simp [mapAlgHom_apply]) (fun v => by simp [mapAlgHom_apply]) hx hν Q
    rw [← h, mapAlgHom_apply, coeff_map]
    rfl
  obtain ⟨M, hM, h_step_28610⟩ := h_step_15425 p m Γ K ι κ hΓ
  have hsum : (aux_sym_6637 p m x' (wittMatrixDef_3 p m 0 k (wittMatrixDef_2 p m S ι κ)) Q).coeff I =
      ∑ I' ∈ (shift p m x' Q).support, ∑ b ∈ (M I' I).support,
        monomial (finsuppDef_14 k b) (monomial (auxDef_5016 k b)
          ((shift p m x Q).coeff I' * algebraMap K S ((M I' I).coeff b))) := by
    have h_step_45126 : ∀ I', (shift p m x' Q).coeff I' = C (C ((shift p m x Q).coeff I')) := by
      intro I'
      have h := aux_lem_12284 (mapAlgHom (IsScalarTower.toAlgHom K S
          (AuxStruct4 (AuxStruct4 S fun _ : ι × κ => m + 1) fun _ : ι => m + 1)))
        (IsScalarTower.toAlgHom K S _) (fun s => by simp [mapAlgHom_apply])
        (fun v => by simp [mapAlgHom_apply]) (x := x) (x' := x')
        (fun l j hj => by simp [hx', aux_sym_3628.map, WittVector.map_coeff, MvPolynomial.algebraMap_apply]) Q
      rw [← h, mapAlgHom_apply, coeff_map]
      simp [MvPolynomial.algebraMap_apply]
    have hz : ∀ v : aux_sym_384 fun _ : ι × κ => m + 1,
        ((fun q : ι × κ => wittMatrixDef_3 p m 0 k (wittMatrixDef_2 p m S ι κ) q.1 q.2) v.1.1).coeff
          v.1.2 = if v.1.1.2 = k then X (auxDef_3896 v) else C (X v) := by
      intro v
      by_cases h : v.1.1.2 = k
      · rw [if_pos h]
        dsimp only
        rw [h, coeff_eq_of_witt_matrix_lem _ _ _ v.2]
        rfl
      · rw [if_neg h]
        simp only [wittMatrixDef_3, h, ↓reduceIte, wittMatrixDef_2, WittVector.map_coeff, coeff_lem_44 _ v.2]
        rfl
    rw [(h_step_28610 _ (wittMatrixDef_3 p m 0 k (wittMatrixDef_2 p m S ι κ)) I).2 x' Q]
    refine Finset.sum_congr rfl fun I' _ => ?_
    rw [h_step_45126 I']
    conv_lhs => rw [(M I' I).as_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [aux_lem_29723 k _ hz b, C_mul_monomial, C_mul_monomial]
  refine ⟨fun γ hγ => ?_, fun γ β aux_sym_8036 => ?_⟩
  · rw [hsum] at hγ
    obtain ⟨I', -, b, hb, rfl, hr⟩ := eq_of_mvpoly_submodule_lem 𝔅 _ _ _ _ _ hγ
    have hs : (shift p m x Q).coeff I' ∉ 𝔅 := fun h => hr (by
      rw [mul_comm, ← Algebra.smul_def]; exact 𝔅.smul_mem _ h)
    have hs0 : (shift p m x Q).coeff I' ≠ 0 := fun h => hs (h ▸ 𝔅.zero_mem)
    have hidx : θ * p ^ m ≤ index p m Γ I' := by
      by_contra hlt; exact hs (h_step_16022 I' (not_le.1 hlt))
    obtain ⟨aux_sym_10077, -, h_step_39347⟩ := hM I' I b hb
    have h1 := finsupp_lem_26 k (fun j => j * p ^ j) b
    have h2 := finsupp_lem_26 k (fun j => p ^ j) b
    have h3 := finsupp_of_sum_lem aux_sym_10077
    have h4 := finsupp_le_of_coeff_lem_2 hQ x hs0
    beta_reduce at h1 h2
    constructor
    · have : (θ + 1) * p ^ m = θ * p ^ m + p ^ m := by ring
      omega
    · omega
  · rw [hsum] at aux_sym_8036
    obtain ⟨I', -, b, hb, rfl, rfl, hr⟩ := of_coeff_lem_10 _ _ _ _ _ aux_sym_8036
    have hs0 : (shift p m x Q).coeff I' ≠ 0 := left_ne_zero_of_mul hr
    obtain ⟨aux_sym_10077, -, -⟩ := hM I' I b hb
    have h2 := finsupp_lem_26 k (fun j => p ^ j) b
    have h3 := finsupp_of_sum_lem aux_sym_10077
    have h4 := finsupp_le_of_coeff_lem_2 hQ x hs0
    beta_reduce at h2
    have hp : (0 : ℝ) < (p : ℝ) ^ m := by
      have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
      positivity
    rw [aux_lem_15331, aux_lem_15331, ← add_div, div_le_iff₀ hp]
    exact_mod_cast (h2.trans h3).le.trans h4

end Top

end aux_sym_5167.AuxNs1036
