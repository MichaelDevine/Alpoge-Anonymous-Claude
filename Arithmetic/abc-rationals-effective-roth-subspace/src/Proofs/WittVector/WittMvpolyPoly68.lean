import Proofs.WittVector.WittNumberFieldMvpoly53
import Proofs.WittVector.WittMvpolyAlgHom5

noncomputable section
namespace aux_sym_4781.AuxNs6255
open aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs2270 (aux_decl_674 witt_alg_hom_lem aux_mem_lem_1915 aux_eq_lem_12973)
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

private abbrev auxDef_4795 (d : ℕ) : Fin 5 × Fin d → ℕ := fun _ => 2

private def algHomDef_165 (K : Type) [CommRing K] {d : ℕ} (i : Fin d) :
    AuxStruct4 K auxDef_7375 →ₐ[K] AuxStruct4 K (auxDef_4795 d) :=
  rename (aux_decl_674 (fun l : Fin 5 => (l, i)) (h_step_5712 := auxDef_7375) (dep := auxDef_4795 d) fun _ => rfl)

section degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

private theorem aux_sym_6652 {x y : ℝ} (h : x ≤ y) : submoduleDef_45 p dep K ω x ≤ submoduleDef_45 p dep K ω y :=
  fun _ hQ => aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hQ a ha).trans h

private theorem aux_mem_lem_2416 : (1 : AuxStruct4 K dep) ∈ submoduleDef_45 p dep K ω 0 := by
  simpa using aux_mem_lem_1507 (Submodule.zero_mem (submoduleDef_45 p dep K ω 0)) 0

private theorem aux_le_lem_6839 (x y : ℝ) :
    submoduleDef_45 p dep K ω x * submoduleDef_45 p dep K ω y ≤ submoduleDef_45 p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ ha _ hb => aux_sym_3570 ha hb

private theorem mem_of_submodule_lem_86 (A B : Submodule K (AuxStruct4 K dep)) {x y : ℝ} {P Q : AuxStruct4 K dep}
    (hP : P ∈ A * submoduleDef_45 p dep K ω x) (hQ : Q ∈ B * submoduleDef_45 p dep K ω y) :
    P * Q ∈ (A * B) * submoduleDef_45 p dep K ω (x + y) := by
  have h := Submodule.mul_mem_mul hP hQ
  rw [mul_mul_mul_comm] at h
  exact mul_le_mul' le_rfl (aux_le_lem_6839 x y) h

private theorem mem_of_submodule_lem_61 (M : Submodule K (AuxStruct4 K dep)) {x y : ℝ} {P Q : AuxStruct4 K dep}
    (hP : P ∈ M * submoduleDef_45 p dep K ω x) (hQ : Q ∈ submoduleDef_45 p dep K ω y) :
    P * Q ∈ M * submoduleDef_45 p dep K ω (x + y) := by
  have h := Submodule.mul_mem_mul hP hQ
  rw [mul_assoc] at h
  exact mul_le_mul' le_rfl (aux_le_lem_6839 x y) h

private theorem mem_of_submodule_lem_71 (M : Submodule K (AuxStruct4 K dep)) {x y : ℝ} {P : AuxStruct4 K dep}
    (hP : P ∈ M * submoduleDef_45 p dep K ω x) (h : x ≤ y) : P ∈ M * submoduleDef_45 p dep K ω y :=
  mul_le_mul' le_rfl (aux_sym_6652 h) hP

private theorem prod_mem_lem_31 {α : Type} (S : Finset α) (f : α → AuxStruct4 K dep) (c : α → ℝ)
    (h : ∀ i ∈ S, f i ∈ submoduleDef_45 p dep K ω (c i)) : ∏ i ∈ S, f i ∈ submoduleDef_45 p dep K ω (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using aux_mem_lem_2416
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact aux_sym_3570 (h j (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem aux_mem_lem_2769 {c γ : ℝ} (hc : 0 ≤ c) {Q : AuxStruct4 K dep}
    (hQ : Q ∈ submoduleDef_45 p dep K ω γ) : Q ∈ submoduleDef_45 p dep K (fun l => c * ω l) (c * γ) := by
  refine aux_sym_6919.2 fun a ha => ?_
  have e : aux_sym_377 p (fun l => c * ω l) a = c * aux_sym_377 p ω a := by
    simp only [aux_sym_377, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (aux_sym_6919.1 hQ a ha) hc

private theorem card_prod_le_of_submodule_lem {α : Type} (M : Submodule K (AuxStruct4 K dep))
    (A : α → Submodule K (AuxStruct4 K dep)) (y : α → AuxStruct4 K dep) {a b c e β : ℝ} (h_step_10953 : e + a ≤ β)
    (h_step_6493 : b ≤ β) (h_step_49435 : c ≤ β) (hA : ∀ i, A i ≤ submoduleDef_45 p dep K ω e)
    (hy : ∀ i, y i ∈ A i * submoduleDef_45 p dep K ω a ⊔ M * submoduleDef_45 p dep K ω b)
    (hc : ∀ i, y i ∈ submoduleDef_45 p dep K ω c) (S : Finset α) :
    (∏ i ∈ S, A i ≤ submoduleDef_45 p dep K ω (S.card * e)) ∧
    ∏ i ∈ S, y i ∈ (∏ i ∈ S, A i) * submoduleDef_45 p dep K ω (S.card * a) ⊔
      M * submoduleDef_45 p dep K ω (S.card * β) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    refine ⟨?_, Submodule.mem_sup_left ?_⟩
    · rw [Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
      exact aux_mem_lem_2416
    · simpa using Submodule.mul_mem_mul (Submodule.one_le.mp le_rfl)
        (aux_mem_lem_2416 (p := p) (ω := ω) (dep := dep) (K := K))
  | insert j S hj ih =>
    obtain ⟨h_step_34693, ihy⟩ := ih
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have hn : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    refine ⟨Submodule.mul_le.2 fun x hx z hz =>
      aux_sym_6652 (by push_cast; linarith) (aux_sym_3570 (hA j hx) (h_step_34693 hz)), ?_⟩
    obtain ⟨x1, hx1, aux_sym_9368, hx2, hxx⟩ := Submodule.mem_sup.1 ihy
    rw [← hxx]
    obtain ⟨aux_sym_2778, hy1, y2, hy2, h_step_17688⟩ := Submodule.mem_sup.1 (hy j)
    have h_step_24964 : x1 ∈ submoduleDef_45 p dep K ω (S.card * e + S.card * a) :=
      Submodule.mul_le.2 (fun u hu v aux_sym_6589 => aux_sym_3570 (h_step_34693 hu) aux_sym_6589) hx1
    have e1 : y j * (x1 + aux_sym_9368) = aux_sym_2778 * x1 + y2 * x1 + aux_sym_9368 * y j := by rw [← h_step_17688]; ring
    rw [e1]
    refine add_mem (add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_))
      (Submodule.mem_sup_right ?_)
    · exact mem_of_submodule_lem_71 _ (mem_of_submodule_lem_86 _ _ hy1 hx1) (by push_cast; linarith)
    · exact mem_of_submodule_lem_71 _ (mem_of_submodule_lem_61 M hy2 h_step_24964)
        (by push_cast; nlinarith [mul_le_mul_of_nonneg_left h_step_10953 hn])
    · exact mem_of_submodule_lem_71 _ (mem_of_submodule_lem_61 M hx2 (hc j)) (by push_cast; nlinarith)

end degrees

section rename
variable {p : ℕ} {K : Type} [CommRing K] {ι κ : Type} {dep : ι → ℕ} {h_step_5712 : κ → ℕ}
  {S : Type} [CommRing S] [Algebra K S]

private theorem aux_eq_lem_11070 (φ : κ → ι) (h : ∀ k, h_step_5712 k = dep (φ k)) (z : aux_sym_3628 p ι S) :
    ev K h_step_5712 (fun k => z (φ k)) = (ev K dep z).comp (rename (aux_decl_674 φ h)) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [AlgHom.comp_apply, rename_X, aux_lem_23598, aux_lem_23598]
  rfl

private theorem aux_mem_lem_1543 (φ : κ → ι) (h : ∀ k, h_step_5712 k = dep (φ k)) {ω : ι → ℝ} {γ : ℝ}
    {Q : AuxStruct4 K h_step_5712} (hQ : Q ∈ submoduleDef_52 p h_step_5712 K (fun k => ω (φ k)) γ) :
    rename (aux_decl_674 φ h) Q ∈ submoduleDef_52 p dep K ω γ := by
  classical
  intro a ha
  obtain ⟨b, rfl, hb⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 ha)
  change γ ≤ aux_sym_377 p ω _
  rw [aux_eq_lem_12973]
  exact hQ (mem_support_iff.2 hb)

end rename

section conj
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d : ℕ}

omit [Fact p.Prime] in
theorem mvpoly_eq_of_poly_ring_hom_lem_2 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (G : Polynomial
    (MvPolynomial (Fin 2) R))
    (m0 : R) (q : Fin 2) :
    mvpolyDef_220 (G.map (MvPolynomial.map φ)) (φ m0) q = MvPolynomial.map φ
      (mvpolyDef_220 G m0 q) := by
  fin_cases q
  · simp only [mvpolyDef_220, mvpolyEvalDef_16, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    rw [Polynomial.eval₂_map, Polynomial.hom_eval₂, MvPolynomial.map_X]
    congr 1
    apply MvPolynomial.ringHom_ext <;> intro x <;> simp
  · simp [mvpolyDef_220]

private theorem witt_ring_hom_lem_11 (i : Fin d) :
    (WittVector.map (p := p) (algHomDef_165 K i : AuxStruct4 K auxDef_7375 →+* AuxStruct4 K (auxDef_4795 d))).comp
      (WittVector.map (p := p) (C : K →+* AuxStruct4 K auxDef_7375)) =
      WittVector.map (p := p) (C : K →+* AuxStruct4 K (auxDef_4795 d)) := by
  ext x j
  simp [WittVector.map_coeff, algHomDef_165]

variable {R : Type} [CommRing R]

private def wittMvpolyPolyDef_10 (σ : Fin d → (R →+* WittVector p K))
    (G : Polynomial (MvPolynomial (Fin 2) R)) (m0 : R) (i : Fin d) :
    aux_sym_3628 p (Fin 2) (AuxStruct4 K auxDef_7375) :=
  fun q => eval₂ (WittVector.map C) (aux_sym_3790 p auxDef_7375 K)
    (mvpolyDef_220 (G.map (MvPolynomial.map (σ i))) (σ i m0) q)

private def wittMvpolyPolyDef_11 (σ : Fin d → (R →+* WittVector p K))
    (G : Polynomial (MvPolynomial (Fin 2) R)) (m0 : R) :
    aux_sym_3628 p (Fin 2 × Fin d) (AuxStruct4 K (auxDef_4795 d)) :=
  fun q => eval₂ ((WittVector.map C).comp (σ q.2)) (fun l => aux_sym_3790 p (auxDef_4795 d) K (l, q.2))
    (mvpolyDef_220 G m0 q.1)

private theorem ring_hom_eq_of_witt_mvpoly_lem_2 (σ : Fin d → (R →+* WittVector p K))
    (G : Polynomial (MvPolynomial (Fin 2) R)) (m0 : R) (i : Fin d) :
    aux_sym_3628.map (algHomDef_165 K i : AuxStruct4 K auxDef_7375 →+* AuxStruct4 K (auxDef_4795 d))
      (wittMvpolyPolyDef_10 σ G m0 i) = fun j => wittMvpolyPolyDef_11 σ G m0 (j, i) := by
  funext j
  simp only [aux_sym_3628.map, wittMvpolyPolyDef_10, wittMvpolyPolyDef_11]
  rw [mvpoly_eq_of_poly_ring_hom_lem_2, eval₂_comp_left, eval₂_map, witt_ring_hom_lem_11]
  congr 1
  funext l
  exact witt_alg_hom_lem (φ := fun l : Fin 5 => (l, i)) (h_step_5712 := auxDef_7375)
    (dep := auxDef_4795 d) (fun _ => rfl) l

omit [Fact p.Prime] in
private theorem aux_eq_lem_4275 (w : aux_sym_3628 p (Fin 5 × Fin d) K) (i : Fin d) (P : AuxStruct4 K auxDef_7375) :
    ev K (auxDef_4795 d) w (algHomDef_165 K i P) = ev K auxDef_7375 (fun l => w (l, i)) P :=
  (DFunLike.congr_fun (aux_eq_lem_11070 (h_step_5712 := auxDef_7375) (dep := auxDef_4795 d)
    (fun l : Fin 5 => (l, i)) (fun _ => rfl) w) P).symm

omit [Fact p.Prime] in
private theorem aux_mem_lem_295 (i : Fin d) {ω : Fin 5 × Fin d → ℝ} {γ : ℝ}
    {Q : AuxStruct4 K auxDef_7375} (hQ : Q ∈ submoduleDef_45 p auxDef_7375 K (fun l => ω (l, i)) γ) :
    algHomDef_165 K i Q ∈ submoduleDef_45 p (auxDef_4795 d) K ω γ :=
  aux_mem_lem_1915 (φ := fun l : Fin 5 => (l, i)) (h_step_5712 := auxDef_7375) (dep := auxDef_4795 d)
    (fun _ => rfl) hQ

private theorem aux_eq_lem_6211 (i : Fin d) (l : Fin 5) :
    algHomDef_165 K i (aux_sym_2528 p auxDef_7375 K (X l)) = aux_sym_2528 p (auxDef_4795 d) K (X (l, i)) := by
  rw [aux_sym_2528, aux_sym_2528, aeval_X, aeval_X, map_pow]
  congr 1
  rw [← witt_alg_hom_lem (p := p) (K := K) (φ := fun l : Fin 5 => (l, i)) (h_step_5712 := auxDef_7375)
    (dep := auxDef_4795 d) (fun _ => rfl) l, WittVector.map_coeff]
  rfl

private theorem le_of_witt_mvpoly_lem_4 (σ : Fin d → (R →+* WittVector p K))
    (G : Polynomial (MvPolynomial (Fin 2) R)) (m0 : R) (i : Fin d) {k k' : ℕ} (hk : k ≤ k') :
    (aux_sym_5167.aux_sym_8787 p K 2 k (wittMvpolyPolyDef_10 σ G m0 i)).map (algHomDef_165 K i).toLinearMap ≤
      aux_sym_5167.aux_sym_8787 p K 2 k' (wittMvpolyPolyDef_11 σ G m0) := by
  intro Q hQ
  obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hQ
  obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hP
  have hA' := Submodule.mem_inf.1 hA
  refine Submodule.mem_map.2 ⟨rename (aux_decl_674 (fun j : Fin 2 => (j, i)) (h_step_5712 := fun _ : Fin 2 => 2)
    (dep := fun _ : Fin 2 × Fin d => 2) fun _ => rfl) A, Submodule.mem_inf.2
      ⟨aux_mem_lem_1543 (ω := 1) _ _ hA'.1,
        aux_mem_lem_1915 (ω := 1) _ (aux_sym_6652 (by exact_mod_cast hk) hA'.2)⟩, ?_⟩
  simp only [AlgHom.toLinearMap_apply]
  rw [aux_eq_lem_16167, ring_hom_eq_of_witt_mvpoly_lem_2]
  exact (DFunLike.congr_fun (aux_eq_lem_11070 (h_step_5712 := fun _ : Fin 2 => 2)
    (dep := fun _ : Fin 2 × Fin d => 2) (fun j : Fin 2 => (j, i)) (fun _ => rfl)
    (wittMvpolyPolyDef_11 σ G m0)) A).symm

private theorem submodule_mem_of_witt_mvpoly_lem_3 (σ : Fin d → (R →+* WittVector p K))
    (G : Polynomial (MvPolynomial (Fin 2) R)) (m0 : R) (n k aux_sym_1615 : ℕ) (hk : aux_sym_1615 ≤ k) (i : Fin d)
    {P : AuxStruct4 K auxDef_7375}
    (hP : P ∈ (Submodule.span K {aux_sym_2528 p auxDef_7375 K (X 0) ^ (n + 1)} ⊔
      aux_sym_5167.aux_sym_8787 p K 2 aux_sym_1615 (wittMvpolyPolyDef_10 σ G m0 i)) * submoduleDef_45 p auxDef_7375 K 1 aux_sym_1615) :
    algHomDef_165 K i P ∈
      Submodule.span K {aux_sym_2528 p (auxDef_4795 d) K (X (0, i)) ^ (n + 1)} *
          submoduleDef_45 p (auxDef_4795 d) K 1 aux_sym_1615 ⊔
        aux_sym_5167.aux_sym_8787 p K 2 k (wittMvpolyPolyDef_11 σ G m0) * submoduleDef_45 p (auxDef_4795 d) K 1 aux_sym_1615 := by
  rw [← Submodule.sup_mul]
  have h1 : Submodule.span K {aux_sym_2528 p auxDef_7375 K (X 0) ^ (n + 1)} ⊔
      aux_sym_5167.aux_sym_8787 p K 2 aux_sym_1615 (wittMvpolyPolyDef_10 σ G m0 i) ≤
      (Submodule.span K {aux_sym_2528 p (auxDef_4795 d) K (X (0, i)) ^ (n + 1)} ⊔
        aux_sym_5167.aux_sym_8787 p K 2 k (wittMvpolyPolyDef_11 σ G m0)).comap (algHomDef_165 K
            i).toLinearMap := by
    refine sup_le ?_ ?_
    · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Submodule.mem_comap,
        AlgHom.toLinearMap_apply, map_pow, aux_eq_lem_6211]
      exact Submodule.mem_sup_left (Submodule.subset_span rfl)
    · exact (Submodule.map_le_iff_le_comap.1 (le_of_witt_mvpoly_lem_4 σ G m0 i hk)).trans
        (Submodule.comap_mono le_sup_right)
  have h2 := Submodule.mem_map_of_mem (f := (algHomDef_165 K i).toLinearMap) hP
  rw [Submodule.map_mul] at h2
  exact mul_le_mul' (Submodule.map_le_iff_le_comap.2 h1)
    (Submodule.map_le_iff_le_comap.2 fun v aux_sym_6589 =>
      Submodule.mem_comap.2 (aux_mem_lem_295 (ω := 1) i aux_sym_6589)) h2

end conj

theorem aux_lem_29345 : wittMvpolySubmoduleDef_17 := by
  intro a N d k p _ R _ σ G m0 z h_step_44867 hτ hk hP
  classical
  choose P hP1 hP2 h_step_9506 h_step_20804 using hP
  set aux_sym_1615 := auxDef_6314 a N
  set n := auxDef_9966 a N
  have aux_sym_10693 : n + 1 ≤ aux_sym_1615 := by simp only [aux_sym_1615, n, auxDef_6314]; omega
  have hdk : (d : ℝ) * aux_sym_1615 ≤ k :=
    mod_cast (Nat.mul_le_mul_right aux_sym_1615 (by omega : d ≤ 2 * d)).trans hk
  have h_step_3830 : (d : ℝ) * (2 * aux_sym_1615) ≤ k := by
    exact_mod_cast (show d * (2 * aux_sym_1615) ≤ k by rw [← mul_assoc, mul_comm d 2]; exact hk)
  refine ⟨∏ i, algHomDef_165 (aux_sym_7932 p) i (P i), ?_, ?_⟩
  · have aux_sym_8921 : ∏ i, algHomDef_165 (aux_sym_7932 p) i (P i) ∈ submoduleDef_45 p (auxDef_4795 d) (aux_sym_7932 p) 1 k :=
      aux_sym_6652 (by simpa using hdk) (prod_mem_lem_31 _ _ (fun _ => (aux_sym_1615 : ℝ))
        fun i _ => aux_mem_lem_295 (ω := 1) i (hP1 i))
    have hwt : ∏ i, algHomDef_165 (aux_sym_7932 p) i (P i) ∈
        submoduleDef_45 p (auxDef_4795 d) (aux_sym_7932 p) (fun q => h_step_44867 * auxDef_4596 a q.1) (d * n * h_step_44867) := by
      refine aux_sym_6652 (le_of_eq ?_) (prod_mem_lem_31 _ _ (fun _ => h_step_44867 * (n : ℝ)) fun i _ =>
        aux_mem_lem_295 (ω := fun q => h_step_44867 * auxDef_4596 a q.1) i
          (aux_mem_lem_2769 hτ (hP2 i)))
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hA : ∀ i : Fin d,
        Submodule.span (aux_sym_7932 p) {aux_sym_2528 p (auxDef_4795 d) (aux_sym_7932 p) (X (0, i)) ^ (n + 1)} ≤
          submoduleDef_45 p (auxDef_4795 d) (aux_sym_7932 p) 1 ((n + 1 : ℕ) : ℝ) := by
      intro i
      rw [Submodule.span_le, Set.singleton_subset_iff]
      have hx : aux_sym_2528 p (auxDef_4795 d) (aux_sym_7932 p) (X (0, i)) ∈
          submoduleDef_45 p (auxDef_4795 d) (aux_sym_7932 p) 1 ((1 : ℕ) : ℝ) :=
        AuxNs2270.aux_mem_lem_382 (mem_of_mvpoly_lem_114 (fun _ => by norm_num) (isHomogeneous_X _ _))
      simpa using aux_mem_lem_1507 hx (n + 1)
    have hy := fun i : Fin d => submodule_mem_of_witt_mvpoly_lem_3 σ G m0 n k aux_sym_1615
      ((Nat.le_mul_of_pos_left aux_sym_1615 (by have := i.pos; omega : 0 < 2 * d)).trans hk) i (h_step_9506 i)
    have hβ : ((n + 1 : ℕ) : ℝ) + aux_sym_1615 ≤ 2 * aux_sym_1615 := by
      have : ((n + 1 : ℕ) : ℝ) ≤ aux_sym_1615 := by exact_mod_cast aux_sym_10693
      linarith
    have key := (card_prod_le_of_submodule_lem _ _ _ hβ (by linarith) (by linarith) hA hy
      (fun i => aux_mem_lem_295 (ω := 1) i (hP1 i)) Finset.univ).2
    rw [Finset.card_univ, Fintype.card_fin, Submodule.prod_span_singleton, Finset.prod_pow] at key
    have h_step_7688 : ∏ i, algHomDef_165 (aux_sym_7932 p) i (P i) ∈
        (Submodule.span (aux_sym_7932 p) {(∏ i : Fin d, aux_sym_2528 p (auxDef_4795 d) (aux_sym_7932 p) (X (0, i))) ^
          (n + 1)} ⊔ aux_sym_5167.aux_sym_8787 p (aux_sym_7932 p) 2 k (wittMvpolyPolyDef_11 σ G m0)) *
          submoduleDef_45 p (auxDef_4795 d) (aux_sym_7932 p) 1 k := by
      refine SetLike.le_def.1 (sup_le ?_ ?_) key
      exacts [mul_le_mul' le_sup_left (aux_sym_6652 hdk), mul_le_mul' le_sup_right (aux_sym_6652 h_step_3830)]
    simp only [aux_sym_5167.null, bot_sup_eq, sup_bot_eq]
    exact Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨aux_sym_8921, hwt⟩, Submodule.mem_iInf _ |>.2 fun _ =>
      h_step_7688⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => by rw [aux_eq_lem_4275]; exact h_step_20804 i

end aux_sym_4781.AuxNs6255
