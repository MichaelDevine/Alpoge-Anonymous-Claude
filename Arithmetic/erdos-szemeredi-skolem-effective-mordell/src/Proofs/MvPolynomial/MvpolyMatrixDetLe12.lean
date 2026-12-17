module
public import Proofs.MvPolynomial.MvpolyIdealPrime4
public import Proofs.General.AuxLemmas212
public import Proofs.WittVector.WittDerivationMvpolyMem
public import Proofs.MvPolynomial.MvpolySubmodulePrime7

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167 AuxNs5837

namespace MvpolyMatrixNs46

private theorem aux_sym_6705 {σ : Type} (f : MvPolynomial σ ℤ) (j : σ) :
    (pderiv j f).totalDegree ≤ f.totalDegree := by
  refine Finset.sup_le fun m hm => ?_
  have hc : f.coeff (m + Finsupp.single j 1) ≠ 0 := by
    intro h
    rw [mem_support_iff, coeff_pderiv, h, zero_mul] at hm
    exact hm rfl
  have h1 := le_totalDegree (mem_support_iff.mpr hc)
  have e : (m + Finsupp.single j 1).sum (fun _ e => e) = m.sum (fun _ e => e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  simp only [e] at h1
  omega

private theorem mvpoly_det_le_of_matrix_lem_9 {σ n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n (MvPolynomial σ ℤ)) (D : ℕ) (h : ∀ a b, (M a b).totalDegree ≤ D) :
    M.det.totalDegree ≤ Fintype.card n * D := by
  rw [Matrix.det_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ' _ => ?_)
  rw [Units.smul_def]
  refine (totalDegree_smul_le _ _).trans ((totalDegree_finsetProd _ _).trans ?_)
  calc ∑ a, (M (σ' a) a).totalDegree ≤ ∑ _a : n, D := Finset.sum_le_sum fun a _ => h _ _
    _ = Fintype.card n * D := by simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]

variable {ι : Type}

variable (p : ℕ) [Fact p.Prime]

variable [Fintype ι] [DecidableEq ι] (V : AuxNs426 ι)

omit [Fintype ι] in
private theorem mvpoly_matrix_le_lem_6 :
    ∃ q : MvPolynomial ι ℤ,
      V.Δ = (Matrix.of fun i j : V.dependent => pderiv (j : ι) (V.eqn i)).det * q ∧
        q.totalDegree ≤ V.Δ.totalDegree := by
  obtain ⟨q, hq⟩ := V.matrix_fld_6
  by_cases hM : (Matrix.of fun i j : V.dependent => pderiv (j : ι) (V.eqn i)).det = 0
  · exact ⟨0, by rw [hq, hM, zero_mul, mul_zero], by simp⟩
  by_cases aux_sym_2439 : q = 0
  · exact ⟨0, by rw [hq, aux_sym_2439], by simp⟩
  refine ⟨q, hq, ?_⟩
  rw [hq, totalDegree_mul_of_isDomain hM aux_sym_2439]
  omega

private def auxDef_14236 : V.dependent → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2) :=
  fun j => X (auxDef_11960 (j : ι))

private theorem prime_lem_27 {s : ℕ} (hs : V.AuxNs597 s) :
    ∃ E : ℕ, E ≤ auxDef_13583 s ∧ ∀ (p : ℕ) [Fact p.Prime] (l : ι),
    ∃ L, AuxNs314 p V 1 (p * E) L ∧
      V.primeDef_119 p * X (auxDef_11960 l) - aux_decl_626 _ L ∈ coeffDef_35 p V E := by
  obtain ⟨q, hq, h_step_32603⟩ := mvpoly_matrix_le_lem_6 V
  set aux_sym_10239 := Matrix.of fun i j : V.dependent => pderiv (j : ι) (V.eqn i) with h_step_12873
  set E : ℕ := q.totalDegree + (∑ d, ∑ i, (aux_sym_10239.adjugate d i).totalDegree) +
    (∑ i, ∑ j, (pderiv j (V.eqn i)).totalDegree) + (∑ i, (V.eqn i).totalDegree) +
    V.Δ.totalDegree with hE
  refine ⟨E, ?_, ?_⟩
  · have hn : Fintype.card V.dependent ≤ s := by
      rw [Fintype.card_coe]
      exact V.dependent.card_le_univ.trans hs.1
    have hm : Fintype.card ι ≤ s := hs.1
    have h_step_43856 : V.Δ.totalDegree ≤ s := hs.2.2.1
    have hpd : ∀ i (j : ι), (pderiv j (V.eqn i)).totalDegree ≤ s := fun i j =>
      (aux_sym_6705 _ _).trans (hs.2.1 i).1
    have hadj : ∀ d i, (aux_sym_10239.adjugate d i).totalDegree ≤ Fintype.card V.dependent * s := by
      intro d i
      rw [Matrix.adjugate_apply]
      refine mvpoly_det_le_of_matrix_lem_9 _ _ fun a b => ?_
      rw [Matrix.updateRow_apply]
      split_ifs
      · by_cases hb : b = d
        · subst hb
          simp
        · simp [hb]
      · simpa [h_step_12873] using hpd a b
    have h1 : ∑ d, ∑ i, (aux_sym_10239.adjugate d i).totalDegree ≤
        Fintype.card V.dependent * (Fintype.card V.dependent * (Fintype.card V.dependent * s)) :=
      calc ∑ d, ∑ i, (aux_sym_10239.adjugate d i).totalDegree
          ≤ ∑ _d : V.dependent, ∑ _i : V.dependent, Fintype.card V.dependent * s :=
            Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun i _ => hadj d i
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have h2 : ∑ i, ∑ j, (pderiv j (V.eqn i)).totalDegree ≤
        Fintype.card V.dependent * (Fintype.card ι * s) :=
      calc ∑ i, ∑ j, (pderiv j (V.eqn i)).totalDegree
          ≤ ∑ _i : V.dependent, ∑ _j : ι, s :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpd i j
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have h3 : ∑ i, (V.eqn i).totalDegree ≤ Fintype.card V.dependent * s :=
      calc ∑ i, (V.eqn i).totalDegree ≤ ∑ _i : V.dependent, s :=
            Finset.sum_le_sum fun i _ => (hs.2.1 i).1
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have g1 := Nat.mul_le_mul hn (Nat.mul_le_mul hn (Nat.mul_le_mul_right s hn))
    have g2 := Nat.mul_le_mul hn (Nat.mul_le_mul_right s hm)
    have aux_sym_8244 := Nat.mul_le_mul_right s hn
    have hqs : q.totalDegree ≤ s := h_step_32603.trans h_step_43856
    have h_step_42058 : E ≤ s + s * (s * (s * s)) + s * (s * s) + s * s + s := by
      rw [hE]
      omega
    refine h_step_42058.trans ?_
    simp only [auxDef_13583]
    nlinarith [Nat.zero_le (s * (s * (s * s))), Nat.zero_le (s * (s * s)), Nat.zero_le (s * s)]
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
      have hS2 : ∀ i, (aux_sym_10239.adjugate d i).totalDegree ≤
          ∑ d', ∑ i', (aux_sym_10239.adjugate d' i').totalDegree := fun i =>
        (Finset.single_le_sum (f := fun i' => (aux_sym_10239.adjugate d i').totalDegree)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
        (Finset.single_le_sum (f := fun d' => ∑ i', (aux_sym_10239.adjugate d' i').totalDegree)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ d))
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
        have hS2 : (aux_sym_10239.adjugate d i).totalDegree ≤
            ∑ d', ∑ i', (aux_sym_10239.adjugate d' i').totalDegree :=
          (Finset.single_le_sum (f := fun i' => (aux_sym_10239.adjugate d i').totalDegree)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
          (Finset.single_le_sum (f := fun d' => ∑ i', (aux_sym_10239.adjugate d' i').totalDegree)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ d))
        have aux_sym_6438 : q.totalDegree + (aux_sym_10239.adjugate d i).totalDegree ≤ E := by rw [hE]; omega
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

private theorem mvpoly_prime_eq_zero_lem {s : ℕ} (hs : V.AuxNs597 s) (k : ℕ) :
    ∀ (p : ℕ) [Fact p.Prime] (A : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2)), A ∈ submoduleDef_45 p _ _ 1 k →
    ∃ (Q : MvPolynomial ι (MvPolynomial ι (aux_sym_1256.aux_sym_7932 p)))
      (B : V.dependent → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2)),
      (∀ m ∈ Q.support, (∀ j ∈ V.dependent, m j = 0) ∧ m.degree ≤ k ∧
        (Q.coeff m).totalDegree ≤ p * auxDef_5193 s k) ∧
      (∀ i, B i ∈ submoduleDef_45 p _ _ 1 (auxDef_461 s k)) ∧
      V.primeDef_119 p ^ k * A = aux_decl_626 _ Q + ∑ i, B i * (V.aux_decl_31 p i).coeff 1 := by
  obtain ⟨N₀, hN₀, hL⟩ := prime_lem_27 V hs
  have h_step_43856 : V.Δ.totalDegree ≤ s := hs.2.2.1
  have hc : k + N₀ * k + k * V.Δ.totalDegree ≤ auxDef_5193 s k := by
    have a := Nat.mul_le_mul_left k hN₀
    have b := Nat.mul_le_mul_left k h_step_43856
    simp only [auxDef_5193]
    nlinarith
  have hk₂ : k + (N₀ + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) * k + k * V.Δ.totalDegree ≤
      auxDef_461 s k := by
    have a := Nat.mul_le_mul_left k hN₀
    have b := Nat.mul_le_mul_left k h_step_43856
    have inner : N₀ + V.Δ.totalDegree + 1 + (k + N₀ * k + k) ≤
        auxDef_13583 s + s + 1 + auxDef_5193 s k + k := by
      simp only [auxDef_5193]
      nlinarith
    have c2 := Nat.mul_le_mul_right k inner
    simp only [auxDef_461]
    omega
  intro p _ A hA
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h_step_12338 : ∀ a ∈ A.support, AuxNs201 p V k (p * (k + N₀ * k + k * V.Δ.totalDegree))
      ((k + (N₀ + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) * k + k * V.Δ.totalDegree : ℕ) : ℝ)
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
    have h1 := mvpoly_lem_203 p V N₀ N₀ (by positivity) k (hL p) a hda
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
      have aux_sym_8407 : (finsuppDef_35 a : ℝ) * (N₀ + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) ≤
          k * (N₀ + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) :=
        mul_le_mul_of_nonneg_right hs (by positivity)
      have aux_sym_6691 : ((k - finsuppDef_35 a : ℕ) : ℝ) * V.Δ.totalDegree ≤ k * V.Δ.totalDegree :=
        mul_le_mul_of_nonneg_right aux_sym_1427 (by positivity)
      push_cast
      linarith
  have hsum : ∀ s : Finset (aux_sym_87 (fun _ : ι => 2)), s ⊆ A.support →
      AuxNs201 p V k (p * (k + N₀ * k + k * V.Δ.totalDegree))
        ((k + (N₀ + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) * k + k * V.Δ.totalDegree : ℕ) : ℝ)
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
  have h_step_41852 : ((k + (N₀ + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) * k +
      k * V.Δ.totalDegree : ℕ) : ℝ) ≤ (auxDef_461 s k : ℝ) := by exact_mod_cast hk₂
  have h_step_30417 := AuxNs201.aux_sym_224 p V hfin (Nat.mul_le_mul_left p hc) h_step_41852
  obtain ⟨Q, hQ, B, hB, hBe⟩ := h_step_30417
  refine ⟨Q, B, fun m hm => ⟨(hQ m hm).1, (hQ m hm).2.1, (hQ m hm).2.2⟩, fun i => hB i, ?_⟩
  rw [← hBe]
  ring

end MvpolyMatrixNs46

open MvpolyMatrixNs46

theorem aux_lem_4119 : auxDef_9330 := by
  intro T C hM ι _ _ V s k hs p _ _ A hA h_step_17180
  obtain ⟨Q, B, hQ, hB, h_step_12015⟩ := mvpoly_prime_eq_zero_lem V hs k p A hA
  set c := auxDef_5193 s k with hc
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have h_step_43856 : V.Δ.totalDegree ≤ s := hs.2.2.1
  have h_step_21559 : ∀ m, (Q.coeff m).totalDegree ≤ p * c := fun m => by
    by_cases hm : m ∈ Q.support
    · exact (hQ m hm).2.2
    · rw [notMem_support_iff.1 hm, totalDegree_zero]
      exact Nat.zero_le _
  have hQp : ∀ m, (Q.coeff m).totalDegree + 1 ≤ p * (c + 1) := fun m => by
    have := h_step_21559 m
    rw [Nat.mul_succ]
    omega
  have hm : ∀ m, ∃ c' : V.dependent → MvPolynomial ι (aux_sym_1256.aux_sym_7932 p),
      (∀ i, (c' i).totalDegree ≤ C s * ((Q.coeff m).totalDegree + 1)) ∧
      map (Int.castRingHom (aux_sym_1256.aux_sym_7932 p)) V.Δ ^ (T s * ((Q.coeff m).totalDegree + 1)) *
          Q.coeff m = ∑ i, c' i * map (Int.castRingHom (aux_sym_1256.aux_sym_7932 p)) (V.eqn i) :=
    fun m => hM ι V s hs (aux_sym_1256.aux_sym_7932 p) (Q.coeff m) (fun S _ _ x hx hΔ =>
      coeff_aeval_eq_zero_of_mvpoly_lem p V A h_step_17180 k Q B (fun m hm => (hQ m hm).1) h_step_12015 m S x hx hΔ)
  choose c' h_step_23709 h_step_54258 using hm
  set Δ' := map (Int.castRingHom (aux_sym_1256.aux_sym_7932 p)) V.Δ with h_step_49070
  set N := p * (T s * (c + 1)) with hN
  have aux_sym_4200 : ∀ m, T s * ((Q.coeff m).totalDegree + 1) ≤ N := fun m => by
    calc T s * ((Q.coeff m).totalDegree + 1) ≤ T s * (p * (c + 1)) :=
          Nat.mul_le_mul_left _ (hQp m)
      _ = N := by rw [hN]; ring
  have key : ∀ m, V.primeDef_119 p ^ (T s * (c + 1)) * mvpolyAlgHomAevalDef_5 (aux_sym_1256.aux_sym_7932 p) (Q.coeff m) =
      ∑ i, mvpolyAlgHomAevalDef_5 (aux_sym_1256.aux_sym_7932 p)
        (Δ' ^ (N - T s * ((Q.coeff m).totalDegree + 1)) * c' m i) *
          (V.aux_decl_31 p i).coeff 0 := by
    intro m
    rw [aux_eq_lem_6560, ← pow_mul, ← map_pow, ← map_mul]
    have e : Δ' ^ (p * (T s * (c + 1))) * Q.coeff m =
        Δ' ^ (N - T s * ((Q.coeff m).totalDegree + 1)) *
          (Δ' ^ (T s * ((Q.coeff m).totalDegree + 1)) * Q.coeff m) := by
      rw [← mul_assoc (Δ' ^ (N - T s * ((Q.coeff m).totalDegree + 1))), ← pow_add,
        Nat.sub_add_cancel (aux_sym_4200 m)]
    rw [e, h_step_54258 m, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_lem_77, ← map_mul, mul_assoc]
  refine ⟨fun i j => if j = 0 then
      ∑ m ∈ Q.support, auxDef_12741 (aux_sym_1256.aux_sym_7932 p) m *
        mvpolyAlgHomAevalDef_5 (aux_sym_1256.aux_sym_7932 p) (Δ' ^ (N - T s * ((Q.coeff m).totalDegree + 1)) * c' m i)
    else V.primeDef_119 p ^ (T s * (c + 1)) * B i, ?_, ?_⟩
  · intro i j
    have hk₂ : (0 : ℝ) ≤ (auxDef_461 s k : ℝ) := by positivity
    by_cases hj : j = 0
    · simp only [hj, ite_true]
      refine Submodule.sum_mem _ fun m h_step_40041 => ?_
      have h1 := aux_mem_lem_1973 p (aux_sym_1256.aux_sym_7932 p) m
      have h2 := mvpoly_mem_lem_28 p (aux_sym_1256.aux_sym_7932 p)
        (Δ' ^ (N - T s * ((Q.coeff m).totalDegree + 1)) * c' m i)
      refine aux_sym_3449 (aux_sym_3570 h1 h2) ?_
      have aux_sym_8921 : (Δ' ^ (N - T s * ((Q.coeff m).totalDegree + 1)) * c' m i).totalDegree ≤
          p * ((c + 1) * (s * T s + C s)) := by
        have a1 := totalDegree_mul (Δ' ^ (N - T s * ((Q.coeff m).totalDegree + 1))) (c' m i)
        have a2 : (Δ' ^ (N - T s * ((Q.coeff m).totalDegree + 1))).totalDegree ≤
            (N - T s * ((Q.coeff m).totalDegree + 1)) * V.Δ.totalDegree :=
          (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (mvpoly_le_of_ring_hom_lem_4 _ _))
        have a3 : (N - T s * ((Q.coeff m).totalDegree + 1)) * V.Δ.totalDegree ≤ N * s :=
          Nat.mul_le_mul (Nat.sub_le _ _) h_step_43856
        have aux_sym_6438 : (c' m i).totalDegree ≤ C s * (p * (c + 1)) :=
          (h_step_23709 m i).trans (Nat.mul_le_mul_left _ (hQp m))
        have aux_sym_6135 : N * s + C s * (p * (c + 1)) = p * ((c + 1) * (s * T s + C s)) := by
          rw [hN]; ring
        omega
      have hm' : ((m.degree : ℕ) : ℝ) ≤ k := by exact_mod_cast (hQ m h_step_40041).2.1
      have hq : (((Δ' ^ (N - T s * ((Q.coeff m).totalDegree + 1)) * c' m i).totalDegree : ℕ) :
          ℝ) / p ≤ ((c + 1) * (s * T s + C s) : ℕ) := by
        rw [div_le_iff₀ hp0]
        have : (((Δ' ^ (N - T s * ((Q.coeff m).totalDegree + 1)) * c' m i).totalDegree : ℕ) :
            ℝ) ≤ (p : ℝ) * (((c + 1) * (s * T s + C s) : ℕ) : ℝ) := by exact_mod_cast aux_sym_8921
        linarith
      simp only [auxDef_5424, ← hc]
      push_cast at hq ⊢
      have : (0 : ℝ) ≤ s := by positivity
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
      refine aux_sym_3449 (aux_sym_3570 (aux_mem_lem_1507 h1 (T s * (c + 1))) (hB i)) ?_
      have aux_sym_1276 : T s * (c + 1) * V.Δ.totalDegree + auxDef_461 s k ≤
          auxDef_5424 T C s k := by
        have a := Nat.mul_le_mul_left (T s * (c + 1)) h_step_43856
        simp only [auxDef_5424, ← hc]
        nlinarith
      have hr : (((T s * (c + 1) * V.Δ.totalDegree + auxDef_461 s k : ℕ)) : ℝ) ≤
          (auxDef_5424 T C s k : ℝ) := by exact_mod_cast aux_sym_1276
      push_cast at hr ⊢
      linarith
  · simp only [Fin.sum_univ_two, ite_true, one_ne_zero, ite_false, Fin.val_zero, Fin.val_one,
      Finset.sum_add_distrib]
    rw [show auxDef_8019 T s k = T s * (c + 1) + k by
      simp only [auxDef_8019, ← hc]; ring]
    rw [pow_add, mul_assoc, h_step_12015, mul_add, coeff_sum_eq_of_mvpoly_lem_62, Finset.mul_sum, Finset.mul_sum]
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

