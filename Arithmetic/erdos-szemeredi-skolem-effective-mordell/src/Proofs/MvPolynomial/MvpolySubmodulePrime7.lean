module
public import Proofs.WittVector.WittDerivationMvpoly2

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167

namespace AuxNs5837

variable {ι : Type}

variable (p : ℕ) [Fact p.Prime]

variable [Fintype ι] [DecidableEq ι] (V : AuxNs426 ι)

def coeffDef_35 (γ : ℝ) : Set (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2)) :=
  {F | ∃ B : V.dependent → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2),
    (∀ i, B i ∈ submoduleDef_45 p _ _ 1 γ) ∧ F = ∑ i, B i * (V.aux_decl_31 p i).coeff 1}

omit [Fintype ι] in
theorem aux_mem_lem_924 (γ : ℝ) : 0 ∈ coeffDef_35 p V γ :=
  ⟨0, fun _ => Submodule.zero_mem _, by simp⟩

omit [Fintype ι] in
theorem aux_mem_lem_2192 {γ : ℝ} {F G : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2)}
    (hF : F ∈ coeffDef_35 p V γ) (hG : G ∈ coeffDef_35 p V γ) :
    F + G ∈ coeffDef_35 p V γ := by
  obtain ⟨B, hB, rfl⟩ := hF
  obtain ⟨B', hB', rfl⟩ := hG
  exact ⟨B + B', fun i => Submodule.add_mem _ (hB i) (hB' i),
    by simp [add_mul, Finset.sum_add_distrib]⟩

omit [Fintype ι] in
theorem aux_mem_lem_1127 {γ γ' : ℝ} (h : γ ≤ γ') {F : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2)}
    (hF : F ∈ coeffDef_35 p V γ) : F ∈ coeffDef_35 p V γ' := by
  obtain ⟨B, hB, rfl⟩ := hF
  exact ⟨B, fun i => aux_sym_3449 (hB i) h, rfl⟩

omit [Fintype ι] in
theorem aux_mem_lem_2487 {γ γ' : ℝ} {G F : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2)}
    (hG : G ∈ submoduleDef_45 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) 1 γ') (hF : F ∈ coeffDef_35 p V γ) :
    G * F ∈ coeffDef_35 p V (γ' + γ) := by
  obtain ⟨B, hB, rfl⟩ := hF
  exact ⟨fun i => G * B i, fun i => aux_sym_3570 hG (hB i), by simp [Finset.mul_sum, mul_assoc]⟩

def AuxNs314 (s N : ℕ) (Q : MvPolynomial ι (MvPolynomial ι (aux_sym_1256.aux_sym_7932 p))) : Prop :=
  ∀ m ∈ Q.support, (∀ j ∈ V.dependent, m j = 0) ∧ m.degree ≤ s ∧ (Q.coeff m).totalDegree ≤ N

omit [Fintype ι] in
theorem AuxNs314.mono {s s' N N' : ℕ}
    {Q : MvPolynomial ι (MvPolynomial ι (aux_sym_1256.aux_sym_7932 p))}
    (h : AuxNs314 p V s N Q) (hs : s ≤ s') (hN : N ≤ N') : AuxNs314 p V s' N' Q :=
  fun m hm => ⟨(h m hm).1, (h m hm).2.1.trans hs, (h m hm).2.2.trans hN⟩

omit [Fintype ι] in
theorem AuxNs314.add {s N : ℕ} {Q Q' : MvPolynomial ι (MvPolynomial ι (aux_sym_1256.aux_sym_7932 p))}
    (h : AuxNs314 p V s N Q) (h' : AuxNs314 p V s N Q') : AuxNs314 p V s N (Q + Q') := by
  intro m hm
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  rcases Finset.mem_union.1 (support_add hm) with hm | hm
  · by_cases hm' : m ∈ Q'.support
    · exact ⟨(h m hm).1, (h m hm).2.1,
        (totalDegree_add _ _).trans (max_le (h m hm).2.2 (h' m hm').2.2)⟩
    · rw [notMem_support_iff.1 hm', add_zero]
      exact h m hm
  · by_cases hm' : m ∈ Q.support
    · exact ⟨(h' m hm).1, (h' m hm).2.1,
        (totalDegree_add _ _).trans (max_le (h m hm').2.2 (h' m hm).2.2)⟩
    · rw [notMem_support_iff.1 hm', zero_add]
      exact h' m hm

omit [Fintype ι] in
theorem AuxNs314.mul {s s' N N' : ℕ}
    {Q Q' : MvPolynomial ι (MvPolynomial ι (aux_sym_1256.aux_sym_7932 p))}
    (h : AuxNs314 p V s N Q) (h' : AuxNs314 p V s' N' Q') :
    AuxNs314 p V (s + s') (N + N') (Q * Q') := by
  intro m hm
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul Q Q' hm)
  refine ⟨fun j hj => by simp [(h a ha).1 j hj, (h' b hb).1 j hj], ?_, ?_⟩
  · rw [map_add]
    exact Nat.add_le_add (h a ha).2.1 (h' b hb).2.1
  · rw [coeff_mul]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => ?_)
    by_cases hx1 : x.1 ∈ Q.support
    · by_cases hx2 : x.2 ∈ Q'.support
      · exact (totalDegree_mul _ _).trans (Nat.add_le_add (h _ hx1).2.2 (h' _ hx2).2.2)
      · rw [notMem_support_iff.1 hx2, mul_zero, totalDegree_zero]
        exact Nat.zero_le _
    · rw [notMem_support_iff.1 hx1, zero_mul, totalDegree_zero]
      exact Nat.zero_le _

omit [Fintype ι] in
theorem mvpoly_lem_180 (g : MvPolynomial ι (aux_sym_1256.aux_sym_7932 p)) :
    AuxNs314 p V 0 g.totalDegree (C g) := by
  intro m hm
  obtain rfl : m = 0 := by
    by_contra aux_sym_8036
    exact mem_support_iff.1 hm (by simp [coeff_C, Ne.symm aux_sym_8036])
  exact ⟨fun _ _ => rfl, by simp, by simp [coeff_C]⟩

omit [Fintype ι] in
theorem mvpoly_lem_286 {l : ι} (hl : l ∉ V.dependent) :
    AuxNs314 p V 1 0 (X l : MvPolynomial ι (MvPolynomial ι (aux_sym_1256.aux_sym_7932 p))) := by
  intro m hm
  rw [support_X, Finset.mem_singleton] at hm
  subst hm
  refine ⟨fun j hj => ?_, by simp, ?_⟩
  · have hlj : l ≠ j := fun h => hl (h ▸ hj)
    simp [hlj]
  · simp

omit [Fintype ι] in
theorem mem_of_mvpoly_lem_112 {s N : ℕ} {Q : MvPolynomial ι (MvPolynomial ι (aux_sym_1256.aux_sym_7932 p))}
    (h : AuxNs314 p V s N Q) :
    aux_decl_626 _ Q ∈ submoduleDef_45 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) 1 ((N : ℝ) / p + s) := by
  rw [coeff_sum_eq_of_mvpoly_lem_62]
  refine Submodule.sum_mem _ fun m hm => ?_
  refine aux_sym_3449 (aux_sym_3570 (mvpoly_mem_lem_28 p _ _) (aux_mem_lem_1973 p _ m)) ?_
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 : ((Q.coeff m).totalDegree : ℝ) ≤ N := by exact_mod_cast (h m hm).2.2
  have h2 : ((m.degree : ℕ) : ℝ) ≤ s := by exact_mod_cast (h m hm).2.1
  have h3 : ((Q.coeff m).totalDegree : ℝ) / p ≤ N / p := div_le_div_of_nonneg_right h1 hp0.le
  linarith

def AuxNs201 (s N : ℕ) (κ : ℝ) (F : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2)) : Prop :=
  ∃ Q, AuxNs314 p V s N Q ∧ V.primeDef_119 p ^ s * F - aux_decl_626 _ Q ∈ coeffDef_35 p V κ

omit [Fintype ι] in
theorem AuxNs201.aux_sym_224 {s N N' : ℕ} {κ κ' : ℝ} {F : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2)}
    (h : AuxNs201 p V s N κ F) (hN : N ≤ N') (hκ : κ ≤ κ') : AuxNs201 p V s N' κ' F := by
  obtain ⟨Q, hQ, hF⟩ := h
  exact ⟨Q, AuxNs314.mono p V hQ le_rfl hN, aux_mem_lem_1127 p V hκ hF⟩

omit [Fintype ι] in
theorem aux_lem_26943 : AuxNs201 p V 0 0 0 1 := by
  refine ⟨C 1, AuxNs314.mono p V (mvpoly_lem_180 p V 1) le_rfl (by simp), ?_⟩
  simpa [aux_decl_626] using aux_mem_lem_924 p V 0

omit [Fintype ι] [DecidableEq ι] in
theorem eq_of_mvpoly_lem_167 (K : Type) [CommRing K] (g : MvPolynomial ι K) :
    aux_decl_626 K (C g) = mvpolyAlgHomAevalDef_5 K g := by
  simp [aux_decl_626]

omit [Fintype ι] [DecidableEq ι] in
theorem aux_mem_lem_1363 (l : ι) :
    (X (auxDef_8925 l) : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2)) ∈
      submoduleDef_45 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) 1 (1 / p) := by
  have h := mvpoly_mem_lem_28 p (aux_sym_1256.aux_sym_7932 p) (X l)
  simpa [mvpolyAlgHomAevalDef_5] using h

omit [Fintype ι] [DecidableEq ι] in
theorem aux_mem_lem_476 (l : ι) :
    (X (auxDef_11960 l) : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2)) ∈
      submoduleDef_45 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) 1 1 := by
  have h := aux_mem_lem_1973 p (aux_sym_1256.aux_sym_7932 p) (Finsupp.single l 1)
  simpa [auxDef_12741, Finsupp.prod_single_index] using h

omit [Fintype ι] in
theorem mvpoly_mem_lem_15 :
    V.primeDef_119 p ∈ submoduleDef_45 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) 1 V.Δ.totalDegree := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [aux_eq_lem_6560]
  refine aux_sym_3449 (aux_mem_lem_1507 (mvpoly_mem_lem_28 p _ _) p) ?_
  have : (((map (Int.castRingHom (aux_sym_1256.aux_sym_7932 p)) V.Δ).totalDegree : ℕ) : ℝ) ≤
      V.Δ.totalDegree := by exact_mod_cast mvpoly_le_of_ring_hom_lem_4 _ _
  rw [mul_div_assoc', div_le_iff₀ hp0]
  nlinarith

omit [Fintype ι] in
theorem AuxNs201.aux_lem_1112 {s N : ℕ} {κ : ℝ} {F : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2)}
    (h : AuxNs201 p V s N κ F) (l : ι) :
    AuxNs201 p V s (N + 1) (κ + 1 / p) (X (auxDef_8925 l) * F) := by
  obtain ⟨Q, hQ, hF⟩ := h
  refine ⟨C (X l) * Q,
    AuxNs314.mono p V (AuxNs314.mul p V (mvpoly_lem_180 p V (X l)) hQ) (by omega) (by simp; omega),
    ?_⟩
  have e : V.primeDef_119 p ^ s * (X (auxDef_8925 l) * F) - aux_decl_626 _ (C (X l) * Q) =
      X (auxDef_8925 l) * (V.primeDef_119 p ^ s * F - aux_decl_626 _ Q) := by
    rw [map_mul, eq_of_mvpoly_lem_167]
    simp only [mvpolyAlgHomAevalDef_5, aeval_X]
    ring
  rw [e, add_comm κ]
  exact aux_mem_lem_2487 p V (aux_mem_lem_1363 p l) hF

omit [Fintype ι] in
theorem AuxNs201.mvpoly_lem_62 {s N M : ℕ} {κ aux_sym_6518 R : ℝ}
    {F : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2)} (h : AuxNs201 p V s N κ F) (hκ : 0 ≤ κ)
    (h_step_30784 : 0 ≤ aux_sym_6518) (l : ι) (L : MvPolynomial ι (MvPolynomial ι (aux_sym_1256.aux_sym_7932 p)))
    (hL : AuxNs314 p V 1 M L)
    (hI : V.primeDef_119 p * X (auxDef_11960 l) - aux_decl_626 _ L ∈ coeffDef_35 p V aux_sym_6518)
    (hR : (N : ℝ) / p + s ≤ R) :
    AuxNs201 p V (s + 1) (M + N) (κ + (aux_sym_6518 + V.Δ.totalDegree + 1 + R))
      (X (auxDef_11960 l) * F) := by
  obtain ⟨Q, hQ, hF⟩ := h
  refine ⟨L * Q, AuxNs314.mono p V (AuxNs314.mul p V hL hQ) (by omega) le_rfl, ?_⟩
  have e : V.primeDef_119 p ^ (s + 1) * (X (auxDef_11960 l) * F) - aux_decl_626 _ (L * Q) =
      (V.primeDef_119 p * X (auxDef_11960 l)) * (V.primeDef_119 p ^ s * F - aux_decl_626 _ Q) +
        aux_decl_626 _ Q * (V.primeDef_119 p * X (auxDef_11960 l) - aux_decl_626 _ L) := by
    rw [map_mul]
    ring
  rw [e]
  have h_step_36501 : (0 : ℝ) ≤ V.Δ.totalDegree := by positivity
  have h_step_12408 : (0 : ℝ) ≤ R := le_trans (by positivity) hR
  refine aux_mem_lem_2192 p V (aux_mem_lem_1127 p V ?_
    (aux_mem_lem_2487 p V (aux_sym_3570 (mvpoly_mem_lem_15 p V) (aux_mem_lem_476 p l)) hF))
    (aux_mem_lem_1127 p V ?_ (aux_mem_lem_2487 p V (mem_of_mvpoly_lem_112 p V hQ) hI))
  · linarith
  · linarith

omit [Fintype ι] in
theorem AuxNs201.aux_decl_132 {s N : ℕ} {κ : ℝ} {F : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2)}
    (h : AuxNs201 p V s N κ F) :
    AuxNs201 p V (s + 1) (p * V.Δ.totalDegree + N) (V.Δ.totalDegree + κ) F := by
  obtain ⟨Q, hQ, hF⟩ := h
  refine ⟨C (map (Int.castRingHom (aux_sym_1256.aux_sym_7932 p)) V.Δ ^ p) * Q,
    AuxNs314.mono p V (AuxNs314.mul p V (mvpoly_lem_180 p V _) hQ) (by omega) ?_, ?_⟩
  · refine Nat.add_le_add_right ((totalDegree_pow _ _).trans ?_) _
    exact Nat.mul_le_mul_left _ (mvpoly_le_of_ring_hom_lem_4 _ _)
  · have e : V.primeDef_119 p ^ (s + 1) * F -
        aux_decl_626 _ (C (map (Int.castRingHom (aux_sym_1256.aux_sym_7932 p)) V.Δ ^ p) * Q) =
        V.primeDef_119 p * (V.primeDef_119 p ^ s * F - aux_decl_626 _ Q) := by
      rw [map_mul, eq_of_mvpoly_lem_167, map_pow, ← aux_eq_lem_6560]
      ring
    rw [e]
    exact aux_mem_lem_2487 p V (mvpoly_mem_lem_15 p V) hF

omit [Fintype ι] in
theorem AuxNs314.aux_sym_191 {s N : ℕ} {Q : MvPolynomial ι (MvPolynomial ι (aux_sym_1256.aux_sym_7932 p))}
    (h : AuxNs314 p V s N Q) : AuxNs314 p V s N (-Q) := by
  intro m hm
  rw [support_neg] at hm
  rw [coeff_neg, totalDegree_neg]
  exact h m hm

omit [Fintype ι] in
theorem AuxNs314.aux_sym_39 {s N : ℕ} {α : Type} (t : Finset α)
    (f : α → MvPolynomial ι (MvPolynomial ι (aux_sym_1256.aux_sym_7932 p)))
    (h : ∀ a ∈ t, AuxNs314 p V s N (f a)) : AuxNs314 p V s N (∑ a ∈ t, f a) :=
  Finset.sum_induction f (AuxNs314 p V s N) (fun _ _ => AuxNs314.add p V)
    (fun m hm => by simp at hm) h

omit [Fintype ι] in
theorem AuxNs201.aux_lem_25717 {s N : ℕ} {κ : ℝ} {F : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2)}
    (h : AuxNs201 p V s N κ F) (l : ι) (e : ℕ) :
    AuxNs201 p V s (N + e) (κ + e / p) (X (auxDef_8925 l) ^ e * F) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    have h1 := AuxNs201.aux_lem_1112 p V ih l
    rw [pow_succ', mul_assoc]
    refine AuxNs201.aux_sym_224 p V h1 (by omega) (le_of_eq ?_)
    push_cast
    ring

omit [Fintype ι] in
theorem AuxNs201.mvpoly_lem_122 {s N M : ℕ} {κ aux_sym_6518 R : ℝ}
    {F : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2)} (h : AuxNs201 p V s N κ F) (hκ : 0 ≤ κ)
    (h_step_30784 : 0 ≤ aux_sym_6518) (l : ι) (L : MvPolynomial ι (MvPolynomial ι (aux_sym_1256.aux_sym_7932 p)))
    (hL : AuxNs314 p V 1 M L)
    (hI : V.primeDef_119 p * X (auxDef_11960 l) - aux_decl_626 _ L ∈ coeffDef_35 p V aux_sym_6518) (e : ℕ)
    (hR : ((N + e * M : ℕ) : ℝ) / p + (s + e) ≤ R) :
    AuxNs201 p V (s + e) (N + e * M) (κ + e * (aux_sym_6518 + V.Δ.totalDegree + 1 + R))
      (X (auxDef_11960 l) ^ e * F) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h_step_12408 : 0 ≤ R := le_trans (by positivity) hR
  induction e with
  | zero => simpa using h
  | succ e ih =>
    have hR' : ((N + e * M : ℕ) : ℝ) / p + (s + e) ≤ R := by
      refine le_trans ?_ hR
      have : ((N + e * M : ℕ) : ℝ) ≤ ((N + (e + 1) * M : ℕ) : ℝ) := by
        exact_mod_cast (by nlinarith : N + e * M ≤ N + (e + 1) * M)
      have := div_le_div_of_nonneg_right this hp0.le
      push_cast at this ⊢
      linarith
    have hκ' : 0 ≤ κ + e * (aux_sym_6518 + V.Δ.totalDegree + 1 + R) := by positivity
    have h1 := AuxNs201.mvpoly_lem_62 (R := R) p V (ih hR') hκ' h_step_30784 l L hL hI
      (by push_cast at hR' ⊢; linarith)
    rw [pow_succ', mul_assoc, show s + (e + 1) = s + e + 1 by omega]
    refine AuxNs201.aux_sym_224 p V h1 (by nlinarith) (le_of_eq ?_)
    push_cast
    ring

omit [Fintype ι] in
theorem AuxNs201.mvpoly_lem_303 {s N : ℕ} {κ : ℝ} {F : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2)}
    (h : AuxNs201 p V s N κ F) (t : ℕ) :
    AuxNs201 p V (s + t) (N + t * (p * V.Δ.totalDegree)) (κ + t * V.Δ.totalDegree) F := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    have h1 := AuxNs201.aux_decl_132 p V ih
    rw [show s + (t + 1) = s + t + 1 by omega]
    refine AuxNs201.aux_sym_224 p V h1 (by nlinarith) (le_of_eq ?_)
    push_cast
    ring

omit [Fintype ι] in
theorem aux_sym_913 (s N : ℕ) (κ : ℝ) : AuxNs201 p V s N κ 0 := by
  refine ⟨0, fun m hm => by simp at hm, ?_⟩
  simpa using aux_mem_lem_924 p V κ

omit [Fintype ι] in
theorem AuxNs201.add {s N : ℕ} {κ : ℝ} {F G : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2)}
    (hF : AuxNs201 p V s N κ F) (hG : AuxNs201 p V s N κ G) : AuxNs201 p V s N κ (F + G) := by
  obtain ⟨Q, hQ, h1⟩ := hF
  obtain ⟨Q', hQ', h2⟩ := hG
  refine ⟨Q + Q', AuxNs314.add p V hQ hQ', ?_⟩
  have e : V.primeDef_119 p ^ s * (F + G) - aux_decl_626 _ (Q + Q') =
      (V.primeDef_119 p ^ s * F - aux_decl_626 _ Q) + (V.primeDef_119 p ^ s * G - aux_decl_626 _ Q') := by
    rw [map_add]
    ring
  rw [e]
  exact aux_mem_lem_2192 p V h1 h2

omit [Fintype ι] in
theorem AuxNs201.aux_lem_207 {s N : ℕ} {κ : ℝ} {F : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2)}
    (hF : AuxNs201 p V s N κ F) (c : aux_sym_1256.aux_sym_7932 p) : AuxNs201 p V s N κ (C c * F) := by
  obtain ⟨Q, hQ, h1⟩ := hF
  refine ⟨C (C c) * Q, AuxNs314.mono p V (AuxNs314.mul p V (mvpoly_lem_180 p V (C c)) hQ)
    (by omega) (by simp), ?_⟩
  have e : V.primeDef_119 p ^ s * (C c * F) - aux_decl_626 _ (C (C c) * Q) =
      C c * (V.primeDef_119 p ^ s * F - aux_decl_626 _ Q) := by
    rw [map_mul, eq_of_mvpoly_lem_167]
    simp only [mvpolyAlgHomAevalDef_5, aeval_C, algebraMap_eq]
    ring
  rw [e]
  have hc : (C c : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2)) ∈
      submoduleDef_45 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) 1 0 := by
    have h2 := mvpoly_mem_lem_28 (ι := ι) p (aux_sym_1256.aux_sym_7932 p) (C c)
    simpa [mvpolyAlgHomAevalDef_5] using h2
  simpa using aux_mem_lem_2487 p V hc h1

def finsuppDef_35 (a : aux_sym_87 (fun _ : ι => 2)) : ℕ :=
  Finsupp.weight (fun v : aux_sym_384 (fun _ : ι => 2) => v.1.2) a

def finsuppDef_6 (a : aux_sym_87 (fun _ : ι => 2)) : ℕ :=
  Finsupp.weight (fun v : aux_sym_384 (fun _ : ι => 2) => 1 - v.1.2) a

omit [Fintype ι] [DecidableEq ι] in
theorem aux_eq_lem_3527 (a : aux_sym_87 (fun _ : ι => 2)) :
    aux_sym_377 p 1 a = (finsuppDef_6 a : ℝ) / p + finsuppDef_35 a := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction with
  | zero => simp [aux_sym_377, finsuppDef_6, finsuppDef_35]
  | single_add v e a _ _ ih =>
    have h1 : aux_sym_377 p 1 (Finsupp.single v e + a) = aux_sym_377 p 1 (Finsupp.single v e) + aux_sym_377 p 1 a :=
      map_add _ _ _
    have e1 : finsuppDef_35 (Finsupp.single v e + a) = e * v.1.2 + finsuppDef_35 a := by
      rw [finsuppDef_35, finsuppDef_35, map_add, Finsupp.weight_single, smul_eq_mul]
    have e2 : finsuppDef_6 (Finsupp.single v e + a) = e * (1 - v.1.2) + finsuppDef_6 a := by
      rw [finsuppDef_6, finsuppDef_6, map_add, Finsupp.weight_single, smul_eq_mul]
    have aux_sym_7858 : aux_sym_377 p 1 (Finsupp.single v e) = e * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ 2) := by
      rw [aux_sym_377, Finsupp.weight_single, nsmul_eq_mul]
      simp [aux_sym_3308]
    rw [h1, ih, e1, e2, aux_sym_7858]
    obtain ⟨⟨l, j⟩, hj⟩ := v
    have hj' : j < 2 := hj
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
    · push_cast
      field_simp
      ring

omit [Fintype ι] [DecidableEq ι] in
theorem of_mvpoly_lem_129 (g : MvPolynomial ι ℤ) :
    aux_sym_2528 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) (map (Int.castRingHom _) g) =
      mvpolyAlgHomAevalDef_5 (aux_sym_1256.aux_sym_7932 p) (map (Int.castRingHom _) g ^ p) := by
  induction g using MvPolynomial.induction_on with
  | C n =>
    have hn : ((n : MvPolynomial ι (aux_sym_1256.aux_sym_7932 p))) ^ p = n := by
      rw [← frobenius_def, map_intCast]
    simp [mvpolyAlgHomAevalDef_5, hn]
  | add f g hf hg =>
    rw [map_add, map_add, hf, hg, add_pow_char, map_add]
  | mul_X f l hf =>
    rw [map_mul, map_mul, hf, mul_pow, map_mul]
    congr 1
    simp [aux_sym_2528, aux_sym_3790, mvpolyAlgHomAevalDef_5, auxDef_8925]

end AuxNs5837

end aux_sym_5167.aux_sym_6953
