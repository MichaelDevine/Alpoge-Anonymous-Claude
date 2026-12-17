import Proofs.WittVector.WittNumberFieldMvpoly19
import Proofs.WittVector.WittMvpolyAlgHom12

noncomputable section
namespace aux_sym_5167.D
open aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs2270 (aux_decl_674 witt_alg_hom_lem aux_mem_lem_1915 aux_eq_lem_12973)
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

abbrev auxDef_654 (d : ℕ) : Fin 5 × Fin d → ℕ := fun _ => 2

def algHomDef_144 (K : Type) [CommRing K] {d : ℕ} (i : Fin d) : AuxStruct4 K aux_decl_560 →ₐ[K] AuxStruct4 K (auxDef_654 d) :=
  rename (aux_decl_674 (fun l : Fin 5 => (l, i)) (h_step_5712 := aux_decl_560) (dep := auxDef_654 d) fun _ => rfl)

section degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem aux_mem_lem_966 {x y : ℝ} {Q : AuxStruct4 K dep} (hQ : Q ∈ submoduleDef_45 p dep K ω x) (h : x ≤ y) : Q ∈ submoduleDef_45 p dep K ω y :=
  aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hQ a ha).trans h

theorem aux_sym_6652 {x y : ℝ} (h : x ≤ y) : submoduleDef_45 p dep K ω x ≤ submoduleDef_45 p dep K ω y := fun _ hQ => aux_mem_lem_966 hQ h

theorem aux_mem_lem_2416 : (1 : AuxStruct4 K dep) ∈ submoduleDef_45 p dep K ω 0 := by
  simpa using aux_mem_lem_1507 (Submodule.zero_mem (submoduleDef_45 p dep K ω 0)) 0

theorem aux_le_lem_6839 (x y : ℝ) : submoduleDef_45 p dep K ω x * submoduleDef_45 p dep K ω y ≤ submoduleDef_45 p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ ha _ hb => aux_sym_3570 ha hb

theorem mem_of_submodule_lem_58 {M M' N N' : Submodule K (AuxStruct4 K dep)} (hM : M ≤ M') (hN : N ≤ N') {x : AuxStruct4 K dep}
    (hx : x ∈ M * N) : x ∈ M' * N' :=
  Submodule.mul_le.2 (fun _ ha _ hb => Submodule.mul_mem_mul (hM ha) (hN hb)) hx

theorem mem_of_submodule_lem_88 (M : Submodule K (AuxStruct4 K dep)) {x y : ℝ} {P Q : AuxStruct4 K dep}
    (hP : P ∈ M * submoduleDef_45 p dep K ω x) (hQ : Q ∈ submoduleDef_45 p dep K ω y) : P * Q ∈ M * submoduleDef_45 p dep K ω (x + y) := by
  have h1 : P * Q ∈ M * submoduleDef_45 p dep K ω x * submoduleDef_45 p dep K ω y := Submodule.mul_mem_mul hP hQ
  rw [mul_assoc] at h1
  exact mem_of_submodule_lem_58 le_rfl (aux_le_lem_6839 x y) h1

theorem mem_of_submodule_lem_15 (M : Submodule K (AuxStruct4 K dep)) {x y : ℝ} {P Q : AuxStruct4 K dep}
    (hP : P ∈ submoduleDef_45 p dep K ω x) (hQ : Q ∈ M * submoduleDef_45 p dep K ω y) : P * Q ∈ M * submoduleDef_45 p dep K ω (y + x) := by
  rw [mul_comm P Q]; exact mem_of_submodule_lem_88 M hQ hP

theorem mem_of_submodule_lem_86 (A B : Submodule K (AuxStruct4 K dep)) {x y : ℝ} {P Q : AuxStruct4 K dep}
    (hP : P ∈ A * submoduleDef_45 p dep K ω x) (hQ : Q ∈ B * submoduleDef_45 p dep K ω y) : P * Q ∈ (A * B) * submoduleDef_45 p dep K ω (x + y) := by
  have h1 : P * Q ∈ A * submoduleDef_45 p dep K ω x * (B * submoduleDef_45 p dep K ω y) := Submodule.mul_mem_mul hP hQ
  rw [mul_mul_mul_comm] at h1
  exact mem_of_submodule_lem_58 le_rfl (aux_le_lem_6839 x y) h1

theorem mem_of_submodule_lem_71 (M : Submodule K (AuxStruct4 K dep)) {x y : ℝ} {P : AuxStruct4 K dep} (hP : P ∈ M * submoduleDef_45 p dep K ω x)
    (h : x ≤ y) : P ∈ M * submoduleDef_45 p dep K ω y :=
  mem_of_submodule_lem_58 le_rfl (aux_sym_6652 h) hP

theorem prod_mem_lem_31 {α : Type} (S : Finset α) (f : α → AuxStruct4 K dep) (c : α → ℝ)
    (h : ∀ i ∈ S, f i ∈ submoduleDef_45 p dep K ω (c i)) : ∏ i ∈ S, f i ∈ submoduleDef_45 p dep K ω (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using aux_mem_lem_2416
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact aux_sym_3570 (h j (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem aux_mem_lem_2226 {c γ : ℝ} (hc : 0 ≤ c) {Q : AuxStruct4 K dep} (hQ : Q ∈ submoduleDef_45 p dep K ω γ) :
    Q ∈ submoduleDef_45 p dep K (fun l => c * ω l) (c * γ) := by
  refine aux_sym_6919.2 fun a ha => ?_
  have h1 := aux_sym_6919.1 hQ a ha
  have e : aux_sym_377 p (fun l => c * ω l) a = c * aux_sym_377 p ω a := by
    simp only [aux_sym_377, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e]
  exact mul_le_mul_of_nonneg_left h1 hc

theorem card_prod_le_of_submodule_lem {α : Type} [DecidableEq α] (M : Submodule K (AuxStruct4 K dep)) (A : α → Submodule K (AuxStruct4 K dep))
    (y : α → AuxStruct4 K dep) {a b c e β : ℝ} (h_step_10953 : e + a ≤ β) (h_step_6493 : b ≤ β) (h_step_49435 : c ≤ β)
    (hA : ∀ i, A i ≤ submoduleDef_45 p dep K ω e)
    (hy : ∀ i, y i ∈ A i * submoduleDef_45 p dep K ω a ⊔ M * submoduleDef_45 p dep K ω b) (hc : ∀ i, y i ∈ submoduleDef_45 p dep K ω c)
    (S : Finset α) :
    (∏ i ∈ S, A i ≤ submoduleDef_45 p dep K ω (S.card * e)) ∧
    ∏ i ∈ S, y i ∈ (∏ i ∈ S, A i) * submoduleDef_45 p dep K ω (S.card * a) ⊔ M * submoduleDef_45 p dep K ω (S.card * β) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    refine ⟨?_, Submodule.mem_sup_left ?_⟩
    · rw [Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
      exact aux_mem_lem_2416
    · have h1 : (1 : AuxStruct4 K dep) ∈ (1 : Submodule K (AuxStruct4 K dep)) := Submodule.one_le.mp le_rfl
      simpa using Submodule.mul_mem_mul h1 (aux_mem_lem_2416 (p := p) (ω := ω))
  | insert j S hj ih =>
    obtain ⟨h_step_34693, ihy⟩ := ih
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have hn : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    refine ⟨Submodule.mul_le.2 fun x hx z hz => aux_mem_lem_966 (aux_sym_3570 (hA j hx) (h_step_34693 hz)) (by push_cast; linarith), ?_⟩
    obtain ⟨x1, hx1, aux_sym_9368, hx2, hxx⟩ := Submodule.mem_sup.1 ihy
    rw [← hxx]
    obtain ⟨aux_sym_2778, hy1, y2, hy2, h_step_17688⟩ := Submodule.mem_sup.1 (hy j)
    have h_step_24964 : x1 ∈ submoduleDef_45 p dep K ω (S.card * e + S.card * a) :=
      Submodule.mul_le.2 (fun u hu v aux_sym_6589 => aux_sym_3570 (h_step_34693 hu) aux_sym_6589) hx1
    have e1 : y j * (x1 + aux_sym_9368) = aux_sym_2778 * x1 + y2 * x1 + y j * aux_sym_9368 := by rw [← h_step_17688]; ring
    rw [e1]
    refine add_mem (add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)) (Submodule.mem_sup_right ?_)
    · exact mem_of_submodule_lem_71 _ (mem_of_submodule_lem_86 _ _ hy1 hx1) (by push_cast; linarith)
    · exact mem_of_submodule_lem_71 _ (mem_of_submodule_lem_88 M hy2 h_step_24964)
        (by push_cast; nlinarith [mul_le_mul_of_nonneg_left h_step_10953 hn])
    · exact mem_of_submodule_lem_71 _ (mem_of_submodule_lem_15 M (hc j) hx2) (by push_cast; nlinarith)

end degrees

section rename
variable {p : ℕ} {K : Type} [CommRing K] {ι κ : Type} {dep : ι → ℕ} {h_step_5712 : κ → ℕ}
  {S : Type} [CommRing S] [Algebra K S]

theorem aux_eq_lem_11070 (φ : κ → ι) (h : ∀ k, h_step_5712 k = dep (φ k)) (z : aux_sym_3628 p ι S) :
    ev K h_step_5712 (fun k => z (φ k)) = (ev K dep z).comp (rename (aux_decl_674 φ h)) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [AlgHom.comp_apply, rename_X, aux_lem_23598, aux_lem_23598]
  rfl

theorem aux_mem_lem_1238 (φ : κ → ι) (h : ∀ k, h_step_5712 k = dep (φ k)) {ω : ι → ℝ} {γ : ℝ} {Q : AuxStruct4 K h_step_5712}
    (hQ : Q ∈ submoduleDef_52 p h_step_5712 K (fun k => ω (φ k)) γ) : rename (aux_decl_674 φ h) Q ∈ submoduleDef_52 p dep K ω γ := by
  classical
  intro a ha
  obtain ⟨b, rfl, hb⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 ha)
  show γ ≤ aux_sym_377 p ω _
  rw [aux_eq_lem_12973]
  exact hQ (mem_support_iff.2 hb)

end rename

section conj
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d : ℕ}

omit [Fact p.Prime] in
theorem aux_lem_14912 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (G : Polynomial (MvPolynomial (Fin 2) R))
    (m0 : R) (q : Fin 2) :
    aux_sym_7793 (G.map (MvPolynomial.map φ)) (φ m0) q = MvPolynomial.map φ (aux_sym_7793 G m0 q) := by
  fin_cases q
  · simp only [aux_sym_7793, auxDef_1973, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    rw [Polynomial.eval₂_map, Polynomial.hom_eval₂, MvPolynomial.map_X]
    congr 1
    apply MvPolynomial.ringHom_ext <;> intro x <;> simp
  · simp [aux_sym_7793]

theorem witt_ring_hom_eq_lem_3 (i : Fin d) :
    (WittVector.map (p := p) (algHomDef_144 K i : AuxStruct4 K aux_decl_560 →+* AuxStruct4 K (auxDef_654 d))).comp
      (WittVector.map (p := p) (C : K →+* AuxStruct4 K aux_decl_560)) = WittVector.map (p := p) (C : K →+* AuxStruct4 K (auxDef_654 d)) := by
  ext x j
  simp [WittVector.map_coeff, algHomDef_144]

variable {R : Type} [CommRing R]

def wittMvpolyRingHomDef_10 (σ : Fin d → (R →+* WittVector p K)) (G : Polynomial (MvPolynomial (Fin 2) R)) (m0 : R) (i : Fin d) :
    aux_sym_3628 p (Fin 2) (AuxStruct4 K fun _ : Fin 5 => 2) :=
  fun q => eval₂ (WittVector.map C) (aux_sym_3790 p aux_decl_560 K) (aux_sym_7793 (G.map (MvPolynomial.map (σ i))) (σ i m0) q)

def wittMvpolyRingHomDef_9 (σ : Fin d → (R →+* WittVector p K)) (G : Polynomial (MvPolynomial (Fin 2) R)) (m0 : R) :
    aux_sym_3628 p (Fin 2 × Fin d) (AuxStruct4 K fun _ : Fin 5 × Fin d => 2) :=
  fun q => eval₂ ((WittVector.map C).comp (σ q.2)) (fun l => aux_sym_3790 p (auxDef_654 d) K (l, q.2)) (aux_sym_7793 G m0 q.1)

theorem ring_hom_eq_of_witt_mvpoly_lem (σ : Fin d → (R →+* WittVector p K)) (G : Polynomial (MvPolynomial (Fin 2) R))
    (m0 : R) (i : Fin d) :
    aux_sym_3628.map (algHomDef_144 K i : AuxStruct4 K aux_decl_560 →+* AuxStruct4 K (auxDef_654 d)) (wittMvpolyRingHomDef_10 σ G m0 i) = fun j => wittMvpolyRingHomDef_9 σ G m0 (j, i) := by
  funext j
  simp only [aux_sym_3628.map, wittMvpolyRingHomDef_10, wittMvpolyRingHomDef_9]
  rw [aux_lem_14912, eval₂_comp_left, eval₂_map, witt_ring_hom_eq_lem_3]
  congr 1
  funext l
  exact witt_alg_hom_lem (φ := fun l : Fin 5 => (l, i)) (h_step_5712 := aux_decl_560) (dep := auxDef_654 d) (fun _ => rfl) l

omit [Fact p.Prime] in
theorem aux_eq_lem_12020 (w : aux_sym_3628 p (Fin 5 × Fin d) K) (i : Fin d) (P : AuxStruct4 K aux_decl_560) :
    ev K (auxDef_654 d) w (algHomDef_144 K i P) = ev K aux_decl_560 (fun l => w (l, i)) P :=
  (DFunLike.congr_fun (aux_eq_lem_11070 (h_step_5712 := aux_decl_560) (dep := auxDef_654 d) (fun l : Fin 5 => (l, i))
    (fun _ => rfl) w) P).symm

omit [Fact p.Prime] in
theorem aux_mem_lem_432 (i : Fin d) {ω : Fin 5 × Fin d → ℝ} {γ : ℝ} {Q : AuxStruct4 K aux_decl_560}
    (hQ : Q ∈ submoduleDef_45 p aux_decl_560 K (fun l => ω (l, i)) γ) : algHomDef_144 K i Q ∈ submoduleDef_45 p (auxDef_654 d) K ω γ :=
  aux_mem_lem_1915 (φ := fun l : Fin 5 => (l, i)) (h_step_5712 := aux_decl_560) (dep := auxDef_654 d) (fun _ => rfl) hQ

theorem aux_eq_lem_10770 (i : Fin d) (l : Fin 5) :
    algHomDef_144 K i (aux_sym_2528 p aux_decl_560 K (X l)) = aux_sym_2528 p (auxDef_654 d) K (X (l, i)) := by
  rw [aux_sym_2528, aux_sym_2528, aeval_X, aeval_X, map_pow]
  congr 1
  rw [← witt_alg_hom_lem (p := p) (K := K) (φ := fun l : Fin 5 => (l, i)) (h_step_5712 := aux_decl_560) (dep := auxDef_654 d)
    (fun _ => rfl) l, WittVector.map_coeff]
  rfl

theorem le_of_witt_mvpoly_lem_3 (σ : Fin d → (R →+* WittVector p K)) (G : Polynomial (MvPolynomial (Fin 2) R))
    (m0 : R) (i : Fin d) {k k' : ℕ} (hk : k ≤ k') :
    (aux_sym_8787 p K 2 k (wittMvpolyRingHomDef_10 σ G m0 i)).map (algHomDef_144 K i).toLinearMap ≤ aux_sym_8787 p K 2 k' (wittMvpolyRingHomDef_9 σ G m0) := by
  intro Q hQ
  obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hQ
  obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hP
  have hA' := Submodule.mem_inf.1 hA
  have hk' : (k : ℝ) ≤ k' := by exact_mod_cast hk
  refine Submodule.mem_map.2 ⟨rename (aux_decl_674 (fun j : Fin 2 => (j, i)) (h_step_5712 := fun _ : Fin 2 => 2)
    (dep := fun _ : Fin 2 × Fin d => 2) fun _ => rfl) A,
    Submodule.mem_inf.2 ⟨aux_mem_lem_1238 (ω := 1) _ _ hA'.1, aux_mem_lem_1915 (ω := 1) _ (aux_mem_lem_966 hA'.2 hk')⟩, ?_⟩
  simp only [AlgHom.toLinearMap_apply]
  rw [aux_eq_lem_16167, ring_hom_eq_of_witt_mvpoly_lem]
  exact (DFunLike.congr_fun (aux_eq_lem_11070 (h_step_5712 := fun _ : Fin 2 => 2) (dep := fun _ : Fin 2 × Fin d => 2)
    (fun j : Fin 2 => (j, i)) (fun _ => rfl) (wittMvpolyRingHomDef_9 σ G m0)) A).symm

theorem submodule_mem_of_witt_mvpoly_lem_5 (σ : Fin d → (R →+* WittVector p K)) (G : Polynomial (MvPolynomial (Fin 2) R)) (m0 : R)
    (n k aux_sym_1615 : ℕ) (hk : aux_sym_1615 ≤ k) (i : Fin d) {P : AuxStruct4 K aux_decl_560}
    (hP : P ∈ (Submodule.span K {aux_sym_2528 p aux_decl_560 K (X 0) ^ (n + 1)} ⊔ aux_sym_8787 p K 2 aux_sym_1615 (wittMvpolyRingHomDef_10 σ G m0 i)) *
      submoduleDef_45 p aux_decl_560 K 1 aux_sym_1615) :
    algHomDef_144 K i P ∈ Submodule.span K {aux_sym_2528 p (auxDef_654 d) K (X (0, i)) ^ (n + 1)} * submoduleDef_45 p (auxDef_654 d) K 1 aux_sym_1615 ⊔
      aux_sym_8787 p K 2 k (wittMvpolyRingHomDef_9 σ G m0) * submoduleDef_45 p (auxDef_654 d) K 1 aux_sym_1615 := by
  rw [← Submodule.sup_mul]
  have h1 : Submodule.span K {aux_sym_2528 p aux_decl_560 K (X 0) ^ (n + 1)} ⊔ aux_sym_8787 p K 2 aux_sym_1615 (wittMvpolyRingHomDef_10 σ G m0 i) ≤
      (Submodule.span K {aux_sym_2528 p (auxDef_654 d) K (X (0, i)) ^ (n + 1)} ⊔ aux_sym_8787 p K 2 k (wittMvpolyRingHomDef_9 σ G m0)).comap
        (algHomDef_144 K i).toLinearMap := by
    refine sup_le ?_ ?_
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      rw [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_pow, aux_eq_lem_10770]
      exact Submodule.mem_sup_left (Submodule.subset_span rfl)
    · exact (Submodule.map_le_iff_le_comap.1 (le_of_witt_mvpoly_lem_3 σ G m0 i hk)).trans
        (Submodule.comap_mono le_sup_right)
  have h2 : (Submodule.span K {aux_sym_2528 p aux_decl_560 K (X 0) ^ (n + 1)} ⊔ aux_sym_8787 p K 2 aux_sym_1615 (wittMvpolyRingHomDef_10 σ G m0 i)) *
      submoduleDef_45 p aux_decl_560 K 1 aux_sym_1615 ≤ ((Submodule.span K {aux_sym_2528 p (auxDef_654 d) K (X (0, i)) ^ (n + 1)} ⊔
        aux_sym_8787 p K 2 k (wittMvpolyRingHomDef_9 σ G m0)) * submoduleDef_45 p (auxDef_654 d) K 1 aux_sym_1615).comap (algHomDef_144 K i).toLinearMap :=
    Submodule.mul_le.2 fun u hu v aux_sym_6589 => by
      rw [Submodule.mem_comap, AlgHom.toLinearMap_apply, map_mul]
      exact Submodule.mul_mem_mul (h1 hu) (aux_mem_lem_432 (ω := 1) i aux_sym_6589)
  exact h2 hP

end conj

theorem aux_lem_19366 : wittMvpolySubmoduleDef_11 := by
  intro a N d k p _ R _ σ G m0 z h_step_44867 hτ hk hP
  classical
  choose P hP1 hP2 h_step_9506 h_step_20804 using hP
  have aux_sym_10693 : aux_decl_457 a N + 1 ≤ aux_sym_1615 a N := by unfold aux_sym_1615; omega
  have h_step_17431 : (d : ℝ) * aux_sym_1615 a N ≤ k := by
    have : d * aux_sym_1615 a N ≤ k := (Nat.mul_le_mul_right (aux_sym_1615 a N) (by omega : d ≤ 2 * d)).trans hk
    exact_mod_cast this
  have h_step_46068 : (d : ℝ) * (2 * aux_sym_1615 a N) ≤ k := by
    have : d * (2 * aux_sym_1615 a N) ≤ k := by rw [← mul_assoc, mul_comm d 2]; exact hk
    exact_mod_cast this
  refine ⟨∏ i, algHomDef_144 (aux_sym_7932 p) i (P i), ?_, ?_⟩
  · have aux_sym_8921 : ∏ i, algHomDef_144 (aux_sym_7932 p) i (P i) ∈ submoduleDef_45 p (auxDef_654 d) (aux_sym_7932 p) 1 k := by
      refine aux_mem_lem_966 (prod_mem_lem_31 _ _ (fun _ => (aux_sym_1615 a N : ℝ)) fun i _ => aux_mem_lem_432 (ω := 1) i (hP1 i)) ?_
      simpa using h_step_17431
    have hwt : ∏ i, algHomDef_144 (aux_sym_7932 p) i (P i) ∈
        submoduleDef_45 p (auxDef_654 d) (aux_sym_7932 p) (fun q => h_step_44867 * wt a q.1) (d * aux_decl_457 a N * h_step_44867) := by
      refine aux_mem_lem_966 (prod_mem_lem_31 _ _ (fun _ => h_step_44867 * (aux_decl_457 a N : ℝ)) fun i _ =>
        aux_mem_lem_432 (ω := fun q => h_step_44867 * wt a q.1) i (aux_mem_lem_2226 hτ (hP2 i))) ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_eq (by ring)
    have h_step_7688 : ∏ i, algHomDef_144 (aux_sym_7932 p) i (P i) ∈
        (Submodule.span (aux_sym_7932 p) {(∏ i : Fin d, aux_sym_2528 p (auxDef_654 d) (aux_sym_7932 p) (X (0, i))) ^ (aux_decl_457 a N + 1)} ⊔
          aux_sym_8787 p (aux_sym_7932 p) 2 k (wittMvpolyRingHomDef_9 σ G m0)) * submoduleDef_45 p (auxDef_654 d) (aux_sym_7932 p) 1 k := by
      have hA : ∀ i : Fin d, Submodule.span (aux_sym_7932 p) {aux_sym_2528 p (auxDef_654 d) (aux_sym_7932 p) (X (0, i)) ^ (aux_decl_457 a N + 1)} ≤
          submoduleDef_45 p (auxDef_654 d) (aux_sym_7932 p) 1 ((aux_decl_457 a N + 1 : ℕ) : ℝ) := by
        intro i
        rw [Submodule.span_le, Set.singleton_subset_iff]
        have hx : aux_sym_2528 p (auxDef_654 d) (aux_sym_7932 p) (X (0, i)) ∈ submoduleDef_45 p (auxDef_654 d) (aux_sym_7932 p) 1 ((1 : ℕ) : ℝ) :=
          AuxNs2270.aux_mem_lem_382 (mem_of_mvpoly_lem_114 (fun _ => by norm_num) (isHomogeneous_X _ _))
        simpa using aux_mem_lem_1507 hx (aux_decl_457 a N + 1)
      have hy := fun i : Fin d => submodule_mem_of_witt_mvpoly_lem_5 σ G m0 (aux_decl_457 a N) k (aux_sym_1615 a N)
        ((Nat.le_mul_of_pos_left (aux_sym_1615 a N) (by have := i.pos; omega : 0 < 2 * d)).trans hk) i (h_step_9506 i)
      have hc : ∀ i : Fin d, algHomDef_144 (aux_sym_7932 p) i (P i) ∈ submoduleDef_45 p (auxDef_654 d) (aux_sym_7932 p) 1 (aux_sym_1615 a N : ℝ) :=
        fun i => aux_mem_lem_432 (ω := 1) i (hP1 i)
      have h0 : (0 : ℝ) ≤ aux_sym_1615 a N := Nat.cast_nonneg _
      have h_step_10953 : ((aux_decl_457 a N + 1 : ℕ) : ℝ) + aux_sym_1615 a N ≤ 2 * aux_sym_1615 a N := by
        have : ((aux_decl_457 a N + 1 : ℕ) : ℝ) ≤ aux_sym_1615 a N := by exact_mod_cast aux_sym_10693
        linarith
      have key := (card_prod_le_of_submodule_lem _ _ _ h_step_10953 (by linarith : (aux_sym_1615 a N : ℝ) ≤ 2 * aux_sym_1615 a N)
        (by linarith : (aux_sym_1615 a N : ℝ) ≤ 2 * aux_sym_1615 a N) hA hy hc Finset.univ).2
      rw [Finset.card_univ, Fintype.card_fin, Submodule.prod_span_singleton, Finset.prod_pow] at key
      exact SetLike.le_def.1 (sup_le
        (Submodule.mul_le.2 fun u hu v aux_sym_6589 => Submodule.mul_mem_mul (Submodule.mem_sup_left hu) (aux_sym_6652 h_step_17431 aux_sym_6589))
        (Submodule.mul_le.2 fun u hu v aux_sym_6589 => Submodule.mul_mem_mul (Submodule.mem_sup_right hu)
          (aux_sym_6652 h_step_46068 aux_sym_6589))) key
    simp only [null, bot_sup_eq, sup_bot_eq]
    exact Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨aux_sym_8921, hwt⟩, Submodule.mem_iInf _ |>.2 fun _ => h_step_7688⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => by rw [aux_eq_lem_12020]; exact h_step_20804 i

end aux_sym_5167.D
