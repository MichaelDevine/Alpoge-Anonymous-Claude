module
public import Proofs.WittVector.WittDerivationMvpolyMem
public import Proofs.MvPolynomial.MvpolySubmodulePrime7

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167

namespace AuxNs5837

variable {ι : Type}

variable (p : ℕ) [Fact p.Prime]

variable [Fintype ι] [DecidableEq ι] (V : AuxNs426 ι)

private def auxDef_14236 : V.dependent → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2) :=
  fun j => X (auxDef_11960 (j : ι))

omit [Fintype ι] in
private theorem prime_lem_27 [Finite ι] : ∃ N₀ aux_sym_6518 : ℕ,
    ∀ (p : ℕ) [Fact p.Prime] (l : ι), ∃ L, AuxNs314 p V 1 (p * N₀) L ∧
      V.primeDef_119 p * X (auxDef_11960 l) - aux_decl_626 _ L ∈ coeffDef_35 p V aux_sym_6518 := by
  have := Fintype.ofFinite ι
  obtain ⟨q, hq⟩ := V.matrix_fld_6
  set aux_sym_10239 := Matrix.of fun i j : V.dependent => pderiv (j : ι) (V.eqn i) with h_step_12873
  set E : ℕ := q.totalDegree + (∑ d, ∑ i, (aux_sym_10239.adjugate d i).totalDegree) +
    (∑ i, ∑ j, (pderiv j (V.eqn i)).totalDegree) + (∑ i, (V.eqn i).totalDegree) +
    V.Δ.totalDegree with hE
  refine ⟨E, E, ?_⟩
  intro p _ l
  by_cases hl : l ∈ V.dependent
  · set d : V.dependent := ⟨l, hl⟩ with hd
    let φ : MvPolynomial ι ℤ →+* MvPolynomial ι (aux_sym_1256.aux_sym_7932 p) :=
      (frobenius (MvPolynomial ι (aux_sym_1256.aux_sym_7932 p)) p).comp (map (Int.castRingHom _))
    have hφ : ∀ g, φ g = map (Int.castRingHom (aux_sym_1256.aux_sym_7932 p)) g ^ p := fun g => rfl
    have h_step_55796 : ∀ g, (φ g).totalDegree ≤ p * g.totalDegree := fun g => by
      rw [hφ]
      exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left p (mvpoly_le_of_ring_hom_lem_4 _ g))
    let ψ : MvPolynomial ι ℤ →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2) :=
      (mvpolyAlgHomAevalDef_5 (aux_sym_1256.aux_sym_7932 p)).toRingHom.comp φ
    have hψ : ∀ g, ψ g = aux_sym_2528 p _ _ (map (Int.castRingHom (aux_sym_1256.aux_sym_7932 p)) g) := fun g => by
      rw [of_mvpoly_lem_129]
      rfl
    choose h h_step_43335 hrel using fun i => mvpoly_coeff_le_lem_40 p V i
    let h_step_25492 : V.dependent → MvPolynomial ι (MvPolynomial ι (aux_sym_1256.aux_sym_7932 p)) := fun i =>
      ∑ j ∈ (V.dependent)ᶜ, C (φ (pderiv j (V.eqn i))) * X j + C (h i)
    let L := -(C (φ q) * ∑ i, C (φ (aux_sym_10239.adjugate d i)) * h_step_25492 i)
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    have hS2 : ∀ i, (aux_sym_10239.adjugate d i).totalDegree ≤
        ∑ d', ∑ i', (aux_sym_10239.adjugate d' i').totalDegree := fun i =>
      (Finset.single_le_sum (f := fun i' => (aux_sym_10239.adjugate d i').totalDegree)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun d' => ∑ i', (aux_sym_10239.adjugate d' i').totalDegree)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ d))
    refine ⟨L, ?_, ?_⟩
    · have hS1 : ∀ i j, (pderiv j (V.eqn i)).totalDegree ≤
          ∑ i', ∑ j', (pderiv j' (V.eqn i')).totalDegree := fun i j =>
        (Finset.single_le_sum (f := fun j' => (pderiv j' (V.eqn i)).totalDegree)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i' => ∑ j', (pderiv j' (V.eqn i')).totalDegree)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      have aux_sym_6639 : ∀ i, (V.eqn i).totalDegree ≤ ∑ i', (V.eqn i').totalDegree := fun i =>
        Finset.single_le_sum (f := fun i' => (V.eqn i').totalDegree)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have h_step_23424 : ∀ i, AuxNs314 p V 1 (p * ((∑ i', ∑ j', (pderiv j' (V.eqn i')).totalDegree) +
          ∑ i', (V.eqn i').totalDegree)) (h_step_25492 i) := by
        intro i
        refine AuxNs314.add p V (AuxNs314.aux_sym_39 p V _ _ fun j hj => ?_) ?_
        · refine AuxNs314.mono p V (AuxNs314.mul p V (mvpoly_lem_180 p V _)
            (mvpoly_lem_286 p V (Finset.mem_compl.1 hj))) le_rfl ?_
          have := (h_step_55796 (pderiv j (V.eqn i))).trans (Nat.mul_le_mul_left p (hS1 i j))
          have h2 := Nat.mul_le_mul_left p
            (Nat.le_add_right (∑ i', ∑ j', (pderiv j' (V.eqn i')).totalDegree)
              (∑ i', (V.eqn i').totalDegree))
          omega
        · refine AuxNs314.mono p V (mvpoly_lem_180 p V _) (Nat.zero_le _) ?_
          have := (h_step_43335 i).trans (Nat.mul_le_mul_left p (aux_sym_6639 i))
          have h2 := Nat.mul_le_mul_left p
            (Nat.le_add_left (∑ i', (V.eqn i').totalDegree)
              (∑ i', ∑ j', (pderiv j' (V.eqn i')).totalDegree))
          omega
      have h_step_37358 : AuxNs314 p V 1 (p * (∑ d', ∑ i', (aux_sym_10239.adjugate d' i').totalDegree) +
          p * ((∑ i', ∑ j', (pderiv j' (V.eqn i')).totalDegree) + ∑ i', (V.eqn i').totalDegree))
          (∑ i, C (φ (aux_sym_10239.adjugate d i)) * h_step_25492 i) := by
        refine AuxNs314.aux_sym_39 p V _ _ fun i _ => ?_
        refine AuxNs314.mono p V (AuxNs314.mul p V (mvpoly_lem_180 p V _) (h_step_23424 i)) le_rfl ?_
        have := (h_step_55796 (aux_sym_10239.adjugate d i)).trans (Nat.mul_le_mul_left p (hS2 i))
        omega
      refine AuxNs314.mono p V (AuxNs314.aux_sym_191 p V
        (AuxNs314.mul p V (mvpoly_lem_180 p V (φ q)) h_step_37358)) le_rfl ?_
      have hq' := h_step_55796 q
      have : p * q.totalDegree + (p * (∑ d', ∑ i', (aux_sym_10239.adjugate d' i').totalDegree) +
          p * ((∑ i', ∑ j', (pderiv j' (V.eqn i')).totalDegree) + ∑ i', (V.eqn i').totalDegree))
          ≤ p * E := by
        rw [hE]
        nlinarith
      omega
    · refine ⟨fun i => ψ (q * aux_sym_10239.adjugate d i), fun i => ?_, ?_⟩
      · refine aux_sym_3449 (mvpoly_mem_lem_28 p _ (φ (q * aux_sym_10239.adjugate d i))) ?_
        have aux_sym_6438 : q.totalDegree + (aux_sym_10239.adjugate d i).totalDegree ≤ E := by
          have := hS2 i
          rw [hE]; omega
        have aux_sym_6135 : (φ (q * aux_sym_10239.adjugate d i)).totalDegree ≤ p * E :=
          (h_step_55796 _).trans (Nat.mul_le_mul_left p ((totalDegree_mul _ _).trans aux_sym_6438))
        have aux_sym_1912 : ((φ (q * aux_sym_10239.adjugate d i)).totalDegree : ℝ) ≤ p * E := by exact_mod_cast aux_sym_6135
        rw [div_le_iff₀ hp0]
        linarith
      · set Mat := ψ.mapMatrix aux_sym_10239 with h_step_19576
        have hadj : ∀ i, ψ (aux_sym_10239.adjugate d i) = Mat.adjugate d i := fun i => by
          rw [h_step_19576, ← RingHom.map_adjugate]
          rfl
        have aux_sym_6395 : V.primeDef_119 p = Mat.det * ψ q := by
          rw [AuxNs426.primeDef_119, ← hψ, hq, map_mul, RingHom.map_det]
        have h_step_12352 : ∀ i, (V.aux_decl_31 p i).coeff 1 =
            Matrix.mulVec Mat (auxDef_14236 p V) i + aux_decl_626 _ (h_step_25492 i) := fun i => by
          rw [hrel i]
          simp only [h_step_25492, map_add, map_sum, map_mul, eq_of_mvpoly_lem_167, Matrix.mulVec, dotProduct,
            auxDef_14236, h_step_19576, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, h_step_12873]
          rw [← Finset.sum_add_sum_compl V.dependent, ← Finset.sum_coe_sort V.dependent]
          simp only [aux_decl_626, eval₂Hom_X', add_assoc, ← hψ]
          rfl
        have hL : aux_decl_626 _ L =
            -(ψ q * Matrix.mulVec Mat.adjugate (fun i => aux_decl_626 _ (h_step_25492 i)) d) := by
          simp only [L, map_neg, map_mul, map_sum, eq_of_mvpoly_lem_167, Matrix.mulVec, dotProduct, ← hadj]
          rfl
        have key : ∑ i, ψ (q * aux_sym_10239.adjugate d i) * (V.aux_decl_31 p i).coeff 1 =
            ψ q * Matrix.mulVec Mat.adjugate (fun i => (V.aux_decl_31 p i).coeff 1) d := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, map_mul, hadj]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
        rw [key, show (fun i => (V.aux_decl_31 p i).coeff 1) =
            Matrix.mulVec Mat (auxDef_14236 p V) + (fun i => aux_decl_626 _ (h_step_25492 i))
              from funext h_step_12352,
          Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
          Matrix.one_mulVec, hL, aux_sym_6395]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, auxDef_14236, hd]
        ring
  · refine ⟨C (map (Int.castRingHom (aux_sym_1256.aux_sym_7932 p)) V.Δ ^ p) * X l, ?_, ?_⟩
    · refine AuxNs314.mono p V (AuxNs314.mul p V (mvpoly_lem_180 p V _) (mvpoly_lem_286 p V hl))
        le_rfl ?_
      have h1 := (totalDegree_pow (map (Int.castRingHom (aux_sym_1256.aux_sym_7932 p)) V.Δ) p).trans
        (Nat.mul_le_mul_left p (mvpoly_le_of_ring_hom_lem_4 _ V.Δ))
      have h2 : V.Δ.totalDegree ≤ E := by rw [hE]; omega
      have h3 := Nat.mul_le_mul_left p h2
      omega
    · have e : V.primeDef_119 p * X (auxDef_11960 l) -
          aux_decl_626 _ (C (map (Int.castRingHom (aux_sym_1256.aux_sym_7932 p)) V.Δ ^ p) * X l) = 0 := by
        rw [map_mul, eq_of_mvpoly_lem_167, aux_eq_lem_6560, map_pow]
        simp [aux_decl_626]
      rw [e]
      exact aux_mem_lem_924 p V _

omit [Fintype ι] in
private theorem mvpoly_lem_203 (N₀ : ℕ) (aux_sym_6518 : ℝ) (h_step_30784 : 0 ≤ aux_sym_6518) (k : ℕ)
    (hL : ∀ l, ∃ L, AuxNs314 p V 1 (p * N₀) L ∧
      V.primeDef_119 p * X (auxDef_11960 l) - aux_decl_626 _ L ∈ coeffDef_35 p V aux_sym_6518)
    (a : aux_sym_87 (fun _ : ι => 2)) (ha : aux_sym_377 p 1 a ≤ k) :
    AuxNs201 p V (finsuppDef_35 a) (finsuppDef_6 a + finsuppDef_35 a * (p * N₀))
      ((finsuppDef_6 a : ℝ) / p +
        finsuppDef_35 a * (aux_sym_6518 + V.Δ.totalDegree + 1 + (k + N₀ * k + k))) (monomial a 1) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  induction a using Finsupp.induction with
  | zero => simpa [finsuppDef_6, finsuppDef_35] using aux_lem_26943 p V
  | single_add v e a _ _ ih =>
    have h1 : aux_sym_377 p 1 (Finsupp.single v e + a) = aux_sym_377 p 1 (Finsupp.single v e) + aux_sym_377 p 1 a :=
      map_add _ _ _
    have aux_sym_4289 : 0 ≤ aux_sym_377 p 1 (Finsupp.single v e) := aux_le_lem_931 (fun _ => zero_le_one) _
    have iha := ih (by linarith)
    have hca := aux_eq_lem_3527 p (Finsupp.single v e + a)
    have e1 : finsuppDef_35 (Finsupp.single v e + a) = e * v.1.2 + finsuppDef_35 a := by
      rw [finsuppDef_35, finsuppDef_35, map_add, Finsupp.weight_single, smul_eq_mul]
    have e2 : finsuppDef_6 (Finsupp.single v e + a) = e * (1 - v.1.2) + finsuppDef_6 a := by
      rw [finsuppDef_6, finsuppDef_6, map_add, Finsupp.weight_single, smul_eq_mul]
    rw [monomial_single_add]
    rw [e1, e2] at hca ⊢
    obtain ⟨⟨l, j⟩, hj⟩ := v
    have hj' : j < 2 := hj
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · have h2 := AuxNs201.aux_lem_25717 p V iha l e
      simp only [mul_zero, zero_add, Nat.sub_zero, mul_one]
      refine AuxNs201.aux_sym_224 p V h2 (le_of_eq (by ring)) (le_of_eq ?_)
      push_cast
      ring
    · obtain ⟨L, h_step_47151, h_step_14086⟩ := hL l
      simp only [mul_one, Nat.sub_self, mul_zero, zero_add] at hca ⊢
      have h_step_18726 : (0 : ℝ) ≤ (finsuppDef_6 a : ℝ) / p := by positivity
      have hR : ((finsuppDef_6 a + finsuppDef_35 a * (p * N₀) + e * (p * N₀) : ℕ) : ℝ) / p +
          (finsuppDef_35 a + e) ≤ (k + N₀ * k + k : ℕ) := by
        have aux_sym_7598 : ((e + finsuppDef_35 a : ℕ) : ℝ) ≤ k := by push_cast at hca ⊢; linarith
        have aux_sym_6646 : (finsuppDef_6 a : ℝ) / p ≤ k := by push_cast at hca; linarith
        have hN : ((e + finsuppDef_35 a : ℕ) : ℝ) * N₀ ≤ k * N₀ :=
          mul_le_mul_of_nonneg_right aux_sym_7598 (by positivity)
        push_cast at aux_sym_7598 hN ⊢
        rw [add_div, add_div]
        have : ((finsuppDef_35 a : ℝ) * (p * N₀)) / p = finsuppDef_35 a * N₀ := by
          field_simp
        have h' : ((e : ℝ) * (p * N₀)) / p = e * N₀ := by field_simp
        rw [this, h']
        nlinarith
      have hκ : (0 : ℝ) ≤ (finsuppDef_6 a : ℝ) / p +
          finsuppDef_35 a * (aux_sym_6518 + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) := by positivity
      have h2 := AuxNs201.mvpoly_lem_122 p V iha hκ h_step_30784 l L h_step_47151 h_step_14086 e hR
      rw [show e + finsuppDef_35 a = finsuppDef_35 a + e by ring]
      refine AuxNs201.aux_sym_224 p V h2 (le_of_eq (by ring)) (le_of_eq ?_)
      push_cast
      ring

omit [Fintype ι] in
private theorem mvpoly_prime_eq_zero_lem [Finite ι] (k : ℕ) : ∃ c k₂ : ℕ, ∀ (p : ℕ) [Fact p.Prime]
    (A : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2)), A ∈ submoduleDef_45 p _ _ 1 k →
    ∃ (Q : MvPolynomial ι (MvPolynomial ι (aux_sym_1256.aux_sym_7932 p)))
      (B : V.dependent → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2)),
      (∀ m ∈ Q.support, (∀ j ∈ V.dependent, m j = 0) ∧ m.degree ≤ k ∧
        (Q.coeff m).totalDegree ≤ p * c) ∧
      (∀ i, B i ∈ submoduleDef_45 p _ _ 1 k₂) ∧
      V.primeDef_119 p ^ k * A = aux_decl_626 _ Q + ∑ i, B i * (V.aux_decl_31 p i).coeff 1 := by
  obtain ⟨N₀, aux_sym_6518, hL⟩ := prime_lem_27 V
  refine ⟨k + N₀ * k + k * V.Δ.totalDegree,
    k + (aux_sym_6518 + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) * k + k * V.Δ.totalDegree, ?_⟩
  intro p _ A hA
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h_step_12338 : ∀ a ∈ A.support, AuxNs201 p V k (p * (k + N₀ * k + k * V.Δ.totalDegree))
      ((k + (aux_sym_6518 + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) * k + k * V.Δ.totalDegree : ℕ) : ℝ)
      (monomial a (A.coeff a)) := by
    intro a ha
    have hda : aux_sym_377 p 1 a ≤ k := (aux_sym_6919.1 hA) a ha
    have hc := aux_eq_lem_3527 p a
    have h_step_18726 : (0 : ℝ) ≤ (finsuppDef_6 a : ℝ) / p := by positivity
    have hs : (finsuppDef_35 a : ℝ) ≤ k := by linarith
    have aux_sym_6646 : (finsuppDef_6 a : ℝ) / p ≤ k := by
      have : (0 : ℝ) ≤ finsuppDef_35 a := by positivity
      linarith
    have hz' : finsuppDef_6 a ≤ p * k := by
      have : (finsuppDef_6 a : ℝ) ≤ p * k := by
        rw [div_le_iff₀ hp0] at aux_sym_6646
        linarith
      exact_mod_cast this
    have hs' : finsuppDef_35 a ≤ k := by exact_mod_cast hs
    have h1 := mvpoly_lem_203 p V N₀ aux_sym_6518 (by positivity) k (hL p) a hda
    have h2 := AuxNs201.mvpoly_lem_303 p V h1 (k - finsuppDef_35 a)
    rw [show finsuppDef_35 a + (k - finsuppDef_35 a) = k by omega] at h2
    have h3 := AuxNs201.aux_lem_207 p V h2 (A.coeff a)
    rw [show monomial a (A.coeff a) = C (A.coeff a) * monomial a 1 by
      rw [C_mul_monomial, mul_one]]
    refine AuxNs201.aux_sym_224 p V h3 ?_ ?_
    · have a1 : finsuppDef_35 a * (p * N₀) ≤ k * (p * N₀) := Nat.mul_le_mul_right _ hs'
      have a2 : (k - finsuppDef_35 a) * (p * V.Δ.totalDegree) ≤ k * (p * V.Δ.totalDegree) :=
        Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      refine (Nat.add_le_add (Nat.add_le_add hz' a1) a2).trans (le_of_eq ?_)
      ring
    · have aux_sym_1427 : ((k - finsuppDef_35 a : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le _ _
      have aux_sym_8407 : (finsuppDef_35 a : ℝ) * (aux_sym_6518 + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) ≤
          k * (aux_sym_6518 + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) :=
        mul_le_mul_of_nonneg_right hs (by positivity)
      have aux_sym_6691 : ((k - finsuppDef_35 a : ℕ) : ℝ) * V.Δ.totalDegree ≤ k * V.Δ.totalDegree :=
        mul_le_mul_of_nonneg_right aux_sym_1427 (by positivity)
      push_cast
      linarith
  have hsum : ∀ s : Finset (aux_sym_87 (fun _ : ι => 2)), s ⊆ A.support →
      AuxNs201 p V k (p * (k + N₀ * k + k * V.Δ.totalDegree))
        ((k + (aux_sym_6518 + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) * k + k * V.Δ.totalDegree : ℕ) : ℝ)
        (∑ a ∈ s, monomial a (A.coeff a)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simpa using aux_sym_913 p V k _ _
    | insert a s ha ih =>
      intro hs
      rw [Finset.sum_insert ha]
      exact AuxNs201.add p V (h_step_12338 a (hs (Finset.mem_insert_self _ _)))
        (ih ((Finset.subset_insert _ _).trans hs))
  have hfin := hsum A.support subset_rfl
  rw [← A.as_sum] at hfin
  obtain ⟨Q, hQ, B, hB, hBe⟩ := hfin
  refine ⟨Q, B, fun m hm => ⟨(hQ m hm).1, (hQ m hm).2.1, (hQ m hm).2.2⟩, fun i => ?_, ?_⟩
  · exact_mod_cast hB i
  · rw [← hBe]
    ring

end AuxNs5837

open AuxNs5837

theorem aux_lem_10452 : auxDef_7148 := by
  intro hS ι _ _ V k
  obtain ⟨T₀, K₀, p₁, hT⟩ := hS ι V
  obtain ⟨c, k₂, hE⟩ := mvpoly_prime_eq_zero_lem V k
  refine ⟨k + 1, k + k₂ + V.Δ.totalDegree + c + K₀, max p₁ T₀, ?_⟩
  intro p _ hp A hA h_step_17180
  obtain ⟨Q, B, hQ, hB, h_step_12015⟩ := hE p A hA
  have hp₁ : p₁ < p := lt_of_le_of_lt (le_max_left _ _) hp
  have hpT : T₀ ≤ p := (le_max_right _ _).trans hp.le
  have hm : ∀ m, ∃ c' : V.dependent → MvPolynomial ι (aux_sym_1256.aux_sym_7932 p),
      (∀ i, (c' i).totalDegree ≤ (Q.coeff m).totalDegree + K₀) ∧
      map (Int.castRingHom (aux_sym_1256.aux_sym_7932 p)) V.Δ ^ T₀ * Q.coeff m =
        ∑ i, c' i * map (Int.castRingHom (aux_sym_1256.aux_sym_7932 p)) (V.eqn i) :=
    fun m => hT p hp₁ (aux_sym_1256.aux_sym_7932 p) (Q.coeff m) (fun S _ _ x hx hΔ =>
      coeff_aeval_eq_zero_of_mvpoly_lem p V A h_step_17180 k Q B (fun m hm => (hQ m hm).1) h_step_12015 m S x hx hΔ)
  choose c' h_step_23709 h_step_54258 using hm
  set Δ' := map (Int.castRingHom (aux_sym_1256.aux_sym_7932 p)) V.Δ with h_step_49070
  have key : ∀ m, V.primeDef_119 p * mvpolyAlgHomAevalDef_5 (aux_sym_1256.aux_sym_7932 p) (Q.coeff m) =
      ∑ i, mvpolyAlgHomAevalDef_5 (aux_sym_1256.aux_sym_7932 p) (Δ' ^ (p - T₀) * c' m i) * (V.aux_decl_31 p i).coeff 0 := by
    intro m
    rw [aux_eq_lem_6560, ← map_pow, ← map_mul]
    have e : Δ' ^ p * Q.coeff m = Δ' ^ (p - T₀) * (Δ' ^ T₀ * Q.coeff m) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hpT]
    rw [e, h_step_54258 m, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_lem_77, ← map_mul, mul_assoc]
  refine ⟨fun i j => if j = 0 then
      ∑ m ∈ Q.support, auxDef_12741 (aux_sym_1256.aux_sym_7932 p) m *
        mvpolyAlgHomAevalDef_5 (aux_sym_1256.aux_sym_7932 p) (Δ' ^ (p - T₀) * c' m i)
    else V.primeDef_119 p * B i, ?_, ?_⟩
  · intro i j
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    by_cases hj : j = 0
    · simp only [hj, ite_true]
      refine Submodule.sum_mem _ fun m h_step_40041 => ?_
      have h1 := aux_mem_lem_1973 p (aux_sym_1256.aux_sym_7932 p) m
      have h2 := mvpoly_mem_lem_28 p (aux_sym_1256.aux_sym_7932 p) (Δ' ^ (p - T₀) * c' m i)
      refine aux_sym_3449 (aux_sym_3570 h1 h2) ?_
      have aux_sym_8921 : (Δ' ^ (p - T₀) * c' m i).totalDegree ≤
          p * (V.Δ.totalDegree + c + K₀) := by
        have a1 := totalDegree_mul (Δ' ^ (p - T₀)) (c' m i)
        have a2 : (Δ' ^ (p - T₀)).totalDegree ≤ (p - T₀) * V.Δ.totalDegree :=
          (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (mvpoly_le_of_ring_hom_lem_4 _ _))
        have a3 := h_step_23709 m i
        have aux_sym_6438 := (hQ m h_step_40041).2.2
        have aux_sym_6135 : (p - T₀) * V.Δ.totalDegree ≤ p * V.Δ.totalDegree :=
          Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        have aux_sym_1912 : K₀ ≤ p * K₀ := Nat.le_mul_of_pos_left _ (Fact.out : p.Prime).pos
        nlinarith
      have hm' : ((m.degree : ℕ) : ℝ) ≤ k := by exact_mod_cast (hQ m h_step_40041).2.1
      have hq : (((Δ' ^ (p - T₀) * c' m i).totalDegree : ℕ) : ℝ) / p ≤
          (V.Δ.totalDegree + c + K₀ : ℕ) := by
        rw [div_le_iff₀ hp0]
        have : (((Δ' ^ (p - T₀) * c' m i).totalDegree : ℕ) : ℝ) ≤
            (p : ℝ) * ((V.Δ.totalDegree + c + K₀ : ℕ) : ℝ) := by exact_mod_cast aux_sym_8921
        linarith
      push_cast at hq ⊢
      linarith
    · simp only [hj, ite_false]
      have h1 : V.primeDef_119 p ∈ submoduleDef_45 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) 1 V.Δ.totalDegree := by
        rw [aux_eq_lem_6560]
        refine aux_sym_3449 (aux_mem_lem_1507 (mvpoly_mem_lem_28 p _ Δ') p) ?_
        have : ((Δ'.totalDegree : ℕ) : ℝ) ≤ V.Δ.totalDegree := by
          exact_mod_cast mvpoly_le_of_ring_hom_lem_4 _ _
        rw [mul_div_assoc']
        rw [div_le_iff₀ hp0]
        nlinarith
      refine aux_sym_3449 (aux_sym_3570 h1 (hB i)) ?_
      push_cast
      have : (0 : ℝ) ≤ k := by positivity
      have : (0 : ℝ) ≤ c := by positivity
      have : (0 : ℝ) ≤ K₀ := by positivity
      linarith
  · simp only [Fin.sum_univ_two, ite_true, one_ne_zero, ite_false, Fin.val_zero, Fin.val_one,
      Finset.sum_add_distrib]
    rw [pow_succ', mul_assoc, h_step_12015, mul_add, coeff_sum_eq_of_mvpoly_lem_62, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← mul_assoc, key m, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      ring

end aux_sym_5167.aux_sym_6953
