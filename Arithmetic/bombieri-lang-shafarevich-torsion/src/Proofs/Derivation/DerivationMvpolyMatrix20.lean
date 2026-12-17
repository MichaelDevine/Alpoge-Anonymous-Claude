module
public import Proofs.MvPolynomial.MvpolyPrimeComputable
public import Proofs.MvPolynomial.MvpolyMatrixDetDefs2
public import Proofs.WittVector.WittMvpolyFinrankLt
public import Proofs.WittVector.WittMvpolySubmodule34
public import Proofs.Derivation.DerivationMvpolySubmodule
public import Proofs.WittVector.WittDerivationMvpoly5

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167 aux_sym_5167.aux_sym_6953.AuxNs2225

section ringHomDef_60

variable {ι : Type} [DecidableEq ι] (p : ℕ) [Fact p.Prime] (V : AuxNs426 ι)

private def coeffDef_20 (i : V.dependent) (F : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2)) :
    AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2) :=
  derivationFinsetSumDef_7 p (derivationSumDef_20 p V i) (mvpolyRingHomEvalDef_16 p V.Δ) ((V.aux_decl_31 p i).coeff 0) F

private def listDef_92 (L : List V.dependent) (F : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2)) :
    AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2) :=
  L.foldr (coeffDef_20 p V) F

private def auxDef_8252 : ℕ :=
  ((Finset.univ : Finset V.dependent).sup fun i => (V.eqn i).totalDegree) + V.Δ.totalDegree +
    (Finset.univ : Finset (V.dependent × V.dependent)).sup fun li =>
      (mvpolyMatrixDef_6 V li.1 li.2).totalDegree

private theorem mvpoly_le_lem_9 (i : V.dependent) : (V.eqn i).totalDegree ≤ auxDef_8252 V := by
  have := Finset.le_sup (f := fun i : V.dependent => (V.eqn i).totalDegree) (Finset.mem_univ i)
  unfold auxDef_8252
  omega

private theorem mvpoly_le_lem_254 : V.Δ.totalDegree ≤ auxDef_8252 V := by
  unfold auxDef_8252
  omega

private theorem mvpoly_le_lem_190 (l i : V.dependent) :
    (mvpolyMatrixDef_6 V l i).totalDegree ≤ auxDef_8252 V := by
  have := Finset.le_sup (f := fun li : V.dependent × V.dependent =>
    (mvpolyMatrixDef_6 V li.1 li.2).totalDegree) (Finset.mem_univ (l, i))
  unfold auxDef_8252
  simp only at this
  omega

omit [DecidableEq ι] in
private theorem aux_lem_10211 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') :
    submoduleDef_45 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) ω γ ≤ submoduleDef_45 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) ω γ' :=
  fun _ hQ => aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hQ a ha).trans h

private theorem aux_eq_zero_lem_792 (i : V.dependent) (s : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2)) :
    derivationSumDef_20 p V i (s ^ p) = 0 := by
  rw [Derivation.leibniz_pow]
  simp

private theorem coeff_mem_lem_22 {ω : ι → ℝ} (hω : ∀ l, 0 ≤ ω l ∧ ω l ≤ 1) (i : V.dependent) :
    (∀ a x, x ∈ submoduleDef_45 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) ω a →
      derivationSumDef_20 p V i x ∈ submoduleDef_45 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) ω
        (a + (auxDef_8252 V : ℝ) / p)) ∧
    mvpolyRingHomEvalDef_16 p V.Δ ∈ submoduleDef_45 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) ω ((auxDef_8252 V : ℝ) / p) ∧
    (V.aux_decl_31 p i).coeff 0 ∈ submoduleDef_45 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) ω
      ((auxDef_8252 V : ℝ) / p) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine ⟨fun a x hx => mem_of_mvpoly_lem_78 p V hω i
    (fun l => mvpoly_le_lem_190 V l i) hx, ?_, ?_⟩
  · exact aux_lem_10211 p
      (div_le_div_of_nonneg_right (by exact_mod_cast mvpoly_le_lem_254 V) hp.le)
      (mvpoly_mem_lem_13 p hω V.Δ)
  · rw [coeff_lem_77]
    exact aux_lem_10211 p
      (div_le_div_of_nonneg_right (by exact_mod_cast mvpoly_le_lem_9 V i) hp.le)
      (mvpoly_mem_lem_13 p hω (V.eqn i))

private theorem aux_lem_13978 (d D : ℝ) (hD : 0 ≤ D) :
    d + ((p - 1 : ℕ) : ℝ) * (D / p + 2 * (D / p) + D / p) ≤ d + 4 * D ∧
      d + ((p - 1 : ℕ) : ℝ) * (D / p + D / p) ≤ d + 4 * D := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 : ((p - 1 : ℕ) : ℝ) / p ≤ 1 := (div_le_one hp).2 (by exact_mod_cast Nat.sub_le p 1)
  have h0 : 0 ≤ ((p - 1 : ℕ) : ℝ) / p := by positivity
  have e1 : ((p - 1 : ℕ) : ℝ) * (D / p + 2 * (D / p) + D / p) = ((p - 1 : ℕ) : ℝ) / p * (4 * D) := by
    ring
  have e2 : ((p - 1 : ℕ) : ℝ) * (D / p + D / p) = ((p - 1 : ℕ) : ℝ) / p * (2 * D) := by ring
  rw [e1, e2]
  constructor <;> nlinarith

private theorem aux_mem_lem_1382 {ω : ι → ℝ} (hω : ∀ l, 0 ≤ ω l ∧ ω l ≤ 1) (i : V.dependent)
    {F : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2)} {d : ℝ}
    (hF : F ∈ submoduleDef_45 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) ω d) :
    coeffDef_20 p V i F ∈ submoduleDef_45 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) ω (d + 4 * auxDef_8252 V) := by
  obtain ⟨hE, hδ, hρ⟩ := coeff_mem_lem_22 p V hω i
  have hD : (0 : ℝ) ≤ (auxDef_8252 V : ℝ) / p := by positivity
  exact aux_lem_10211 p (aux_lem_13978 p d _ (Nat.cast_nonneg _)).1
    (aux_mem_lem_2520 (p := p) (E := derivationSumDef_20 p V i) (δ₀ := mvpolyRingHomEvalDef_16 p V.Δ)
      (ρ := (V.aux_decl_31 p i).coeff 0) (aux_sym_6440 := fun γ => submoduleDef_45 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) ω γ)
      (fun _ _ _ _ hx hy => aux_sym_3570 hx hy) (fun _ _ h => aux_lem_10211 p h) hD hD hD hδ hρ hE hF)

private theorem mem_of_list_lem_51 {ω : ι → ℝ} (hω : ∀ l, 0 ≤ ω l ∧ ω l ≤ 1) (L : List V.dependent)
    {F : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2)} {d : ℝ}
    (hF : F ∈ submoduleDef_45 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) ω d) :
    listDef_92 p V L F ∈
      submoduleDef_45 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) ω (d + L.length * (4 * auxDef_8252 V)) := by
  induction L with
  | nil => simpa [listDef_92] using hF
  | cons i L ih =>
    refine aux_lem_10211 p (le_of_eq ?_) (aux_mem_lem_1382 p V hω i ih)
    simp only [List.length_cons]
    push_cast
    ring

private theorem eq_of_list_lem_17 (L : List V.dependent) (F G : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2)) :
    listDef_92 p V L (F + G) = listDef_92 p V L F + listDef_92 p V L G := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    simp only [listDef_92, List.foldr_cons] at ih ⊢
    rw [ih]
    exact aux_eq_lem_16081 _ _ _ _ _ _

private theorem eq_of_list_lem_129 (L : List V.dependent) {s : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2)}
    (hs : ∀ i, derivationSumDef_20 p V i s = 0) (F : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2)) :
    listDef_92 p V L (s * F) = s * listDef_92 p V L F := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    simp only [listDef_92, List.foldr_cons] at ih ⊢
    rw [ih]
    exact aux_eq_lem_15276 _ _ _ _ (hs i) _

private theorem eval_of_list_lem (z : ι → ℤ) (hz : ∀ i, eval z (V.eqn i) = 0)
    (L : List V.dependent) (F : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2)) :
    ev (aux_sym_1256.aux_sym_7932 p) _ (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) z) (listDef_92 p V L F) =
      (eval z V.Δ : aux_sym_1256.aux_sym_7932 p) ^ (2 * (p - 1) * L.length) *
        ev (aux_sym_1256.aux_sym_7932 p) _ (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) z) F := by
  induction L with
  | nil => simp [listDef_92]
  | cons i L ih =>
    simp only [listDef_92, List.foldr_cons] at ih ⊢
    rw [coeffDef_20, eq_of_alg_hom_lem_34 p _ _ _ (Fact.out : p.Prime).pos, ih, eval_of_mvpoly_lem_17]
    · rw [List.length_cons]
      ring
    · rw [coeff_lem_77, eval_of_mvpoly_lem_17, hz, Int.cast_zero]

private def coeffListSumDef (L : List V.dependent) (d : ℝ) (F : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2)) :
    Prop :=
  ∃ A B C : V.dependent → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2),
    (∀ i, A i ∈ submoduleDef_45 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) 1 d ∧
      B i ∈ submoduleDef_45 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) 1 d ∧
        C i ∈ submoduleDef_45 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) 1 d) ∧
    (∀ i ∈ L, A i = 0) ∧
    F = ∑ i, ((V.aux_decl_31 p i).coeff 0 * A i +
      ((V.aux_decl_31 p i).coeff 1 * B i + (V.aux_decl_31 p i).coeff 0 ^ p * C i))

private theorem aux_eq_zero_lem_1246 (i : V.dependent) : coeffDef_20 p V i 0 = 0 := by
  unfold coeffDef_20
  simpa using aux_eq_lem_15276 p (derivationSumDef_20 p V i) (mvpolyRingHomEvalDef_16 p V.Δ)
    ((V.aux_decl_31 p i).coeff 0) (s := 0) (map_zero _) 0

private theorem of_list_lem_63 (i : V.dependent) {L : List V.dependent} {d : ℝ}
    {F : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2)} (h : coeffListSumDef p V L d F) :
    coeffListSumDef p V (i :: L) (d + 4 * auxDef_8252 V) (coeffDef_20 p V i F) := by
  obtain ⟨A, B, C, aux_sym_8921, hL, rfl⟩ := h
  have h1 : ∀ l : ι, (0 : ℝ) ≤ (1 : ι → ℝ) l ∧ (1 : ι → ℝ) l ≤ 1 := fun _ => ⟨zero_le_one, le_rfl⟩
  obtain ⟨hE, hδ, hρ⟩ := coeff_mem_lem_22 p V h1 i
  have hD : (0 : ℝ) ≤ (auxDef_8252 V : ℝ) / p := by positivity
  have h_step_835 := aux_lem_13978 p d _ (Nat.cast_nonneg (auxDef_8252 V))
  have hmul : ∀ a b x y, x ∈ submoduleDef_45 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) 1 a →
      y ∈ submoduleDef_45 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) 1 b →
        x * y ∈ submoduleDef_45 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) 1 (a + b) := fun _ _ _ _ hx hy => aux_sym_3570 hx hy
  have h_step_28124 : derivationSumDef_20 p V i ((V.aux_decl_31 p i).coeff 0) = mvpolyRingHomEvalDef_16 p V.Δ := by
    simp [coeff_eq_lem_41]
  have h_step_24795 : derivationSumDef_20 p V i ((V.aux_decl_31 p i).coeff 1) =
      -((V.aux_decl_31 p i).coeff 0 ^ (p - 1) * mvpolyRingHomEvalDef_16 p V.Δ) := by
    simp [coeff_eq_lem_119]
  obtain ⟨Y, hY, h_step_5948⟩ := aux_eq_lem_4560 (p := p) (E := derivationSumDef_20 p V i)
    (δ₀ := mvpolyRingHomEvalDef_16 p V.Δ) (ρ := (V.aux_decl_31 p i).coeff 0) (ρ₁ := (V.aux_decl_31 p i).coeff 1)
    (aux_sym_6440 := fun γ => submoduleDef_45 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) 1 γ) h_step_28124 h_step_24795
    hmul (fun _ _ h => aux_lem_10211 p h) hD hD hD hδ hρ hE (aux_sym_8921 i).2.1
  obtain ⟨Z, aux_sym_5944⟩ : ∃ Z : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2), Z = -((((p - 1).factorial :
      aux_sym_1256.aux_sym_7932 p)⁻¹) •
    ((-1) ^ p * auxDef_8631 (derivationSumDef_20 p V i) (mvpolyRingHomEvalDef_16 p V.Δ) (p - 1) (A i))) := ⟨_, rfl⟩
  have h_step_12919 : Z ∈ submoduleDef_45 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) 1 (d + 4 * auxDef_8252 V) := by
    have hc := aux_mem_lem_144 (E := derivationSumDef_20 p V i) (δ₀ := mvpolyRingHomEvalDef_16 p V.Δ)
      (aux_sym_6440 := fun γ => submoduleDef_45 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) 1 γ) hmul
      (fun _ _ h => aux_lem_10211 p h) hδ hE (aux_sym_8921 i).1 (p - 1)
    have hc' := aux_lem_10211 p h_step_835.2 hc
    rw [aux_sym_5944]
    refine Submodule.neg_mem _ (Submodule.smul_mem _ _ ?_)
    rcases neg_one_pow_eq_or (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2)) p with h | h <;> rw [h]
    · rwa [one_mul]
    · rw [neg_one_mul]
      exact Submodule.neg_mem _ hc'
  refine ⟨fun j => if j = i then 0 else coeffDef_20 p V i (A j), fun j => coeffDef_20 p V i (B j),
    fun j => coeffDef_20 p V i (C j) + if j = i then Z + Y else 0, fun j => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact Submodule.zero_mem _
    · exact aux_mem_lem_1382 p V h1 i (aux_sym_8921 j).1
  · exact aux_mem_lem_1382 p V h1 i (aux_sym_8921 j).2.1
  · refine Submodule.add_mem _ (aux_mem_lem_1382 p V h1 i (aux_sym_8921 j).2.2) ?_
    split_ifs
    · exact Submodule.add_mem _ h_step_12919 (aux_lem_10211 p h_step_835.1 hY)
    · exact Submodule.zero_mem _
  · intro j hj
    rcases List.mem_cons.1 hj with rfl | hj
    · simp
    · simp only [hL j hj, ite_eq_left_iff]
      intro _
      exact aux_eq_zero_lem_1246 p V i
  · unfold coeffDef_20
    rw [sum_eq_of_finset_lem_164]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [aux_eq_lem_16081, aux_eq_lem_16081, aux_eq_lem_15276 _ _ _ _ (aux_eq_zero_lem_792 p V i _)]
    by_cases hji : j = i
    · subst hji
      rw [of_prime_lem_111 p _ _ _ (Fact.out : p.Prime) h_step_28124, h_step_5948]
      simp only [↓reduceIte]
      rw [← aux_sym_5944]
      ring
    · have h0 : derivationSumDef_20 p V i ((V.aux_decl_31 p j).coeff 0) = 0 := by
        simp [coeff_eq_lem_41, Ne.symm hji]
      have h_step_48525 : derivationSumDef_20 p V i ((V.aux_decl_31 p j).coeff 1) = 0 := by
        simp [coeff_eq_lem_119, Ne.symm hji]
      rw [aux_eq_lem_15276 _ _ _ _ h0, aux_eq_lem_15276 _ _ _ _ h_step_48525]
      simp only [hji, ↓reduceIte, add_zero]

private theorem of_list_lem_25 (L L' : List V.dependent) {d : ℝ}
    {F : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2)} (h : coeffListSumDef p V L' d F) :
    coeffListSumDef p V (L ++ L') (d + L.length * (4 * auxDef_8252 V)) (listDef_92 p V L F) := by
  induction L with
  | nil => simpa [listDef_92] using h
  | cons i L ih =>
    have := of_list_lem_63 p V i ih
    simp only [listDef_92, List.foldr_cons, List.cons_append, List.length_cons] at this ⊢
    rw [show d + ((L.length + 1 : ℕ) : ℝ) * (4 * (auxDef_8252 V : ℝ)) =
      d + L.length * (4 * auxDef_8252 V) + 4 * auxDef_8252 V by push_cast; ring]
    exact this

end ringHomDef_60

private theorem aux_mem_lem_2213 {ι : Type} (p : ℕ) [Fact p.Prime] {ω : ι → ℝ}
    (hω : ∀ l, 0 ≤ ω l ∧ ω l ≤ 1) (u : ι) :
    aux_sym_2528 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) (X u) ∈ submoduleDef_45 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) ω 1 := by
  classical
  rw [aux_lem_25201]
  simpa using aux_mem_lem_1564 p hω u 1

private theorem coeff_mem_of_prime_lem {ι : Type} [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (V : AuxNs426 ι) {k' : ℕ} (hk : 1 ≤ k') (i : V.dependent) :
    (V.aux_decl_31 p i).coeff 1 ∈ aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) 2 k' (V.aux_decl_31 p) ∧
      (V.aux_decl_31 p i).coeff 0 ^ p ∈ aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) 2 k' (V.aux_decl_31 p) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h_step_40436 : aux_sym_377 p 1 (Finsupp.single (auxDef_6998 i) 1) = 1 := by
    simp [aux_sym_377, Finsupp.weight_single, aux_eq_lem_6158]
  have h_step_47511 : aux_sym_377 p 1 (Finsupp.single (aux_decl_236 i) p) = 1 := by
    simp [aux_sym_377, Finsupp.weight_single, aux_eq_lem_15216, hp0]
  have hk' : (1 : ℝ) ≤ k' := by exact_mod_cast hk
  refine ⟨Submodule.mem_map.2 ⟨X (auxDef_6998 i), Submodule.mem_inf.2 ⟨aux_iff_lem_1923.2 ?_, aux_sym_6919.2 ?_⟩, ?_⟩,
    Submodule.mem_map.2 ⟨X (aux_decl_236 i) ^ p, Submodule.mem_inf.2 ⟨aux_iff_lem_1923.2 ?_, aux_sym_6919.2 ?_⟩, ?_⟩⟩
  · intro a ha
    rw [support_X, Finset.mem_singleton] at ha
    rw [ha, h_step_40436]
  · intro a ha
    rw [support_X, Finset.mem_singleton] at ha
    rw [ha, h_step_40436]
    exact hk'
  · change ev (aux_sym_1256.aux_sym_7932 p) (fun _ : V.dependent => 2) (V.aux_decl_31 p) (X (auxDef_6998 i)) = _
    unfold ev
    rw [aeval_X]
    rfl
  · intro a ha
    rw [support_X_pow, Finset.mem_singleton] at ha
    rw [ha, h_step_47511]
  · intro a ha
    rw [support_X_pow, Finset.mem_singleton] at ha
    rw [ha, h_step_47511]
    exact hk'
  · change ev (aux_sym_1256.aux_sym_7932 p) (fun _ : V.dependent => 2) (V.aux_decl_31 p)
      (X (aux_decl_236 i) ^ p) = _
    unfold ev
    rw [map_pow, aeval_X]
    rfl

private theorem card_ne_zero_of_prime_coeff_lem {ι : Type} [DecidableEq ι] (V : AuxNs426 ι)
    (k T k₁ a p : ℕ) [Fact p.Prime] (τ : ι → ℝ) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1) (u : ι) (γ : ℝ)
    (P R : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2))
    (B : V.dependent → Fin 2 → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2))
    (h_step_13890 : P ∈ submoduleDef_45 p _ _ 1 k) (h_step_52766 : R ∈ submoduleDef_45 p _ _ 1 k) (h_step_14665 : P ∈ submoduleDef_45 p _ _ τ γ)
    (hB : ∀ i j, B i j ∈ submoduleDef_45 p _ _ 1 k₁)
    (hrel : V.primeDef_119 p ^ T * (P - aux_sym_2528 p _ _ (X u) * R) =
      ∑ i, ∑ j, B i j * (V.aux_decl_31 p i).coeff j)
    (z : ι → ℤ) (hz : ∀ i, eval z (V.eqn i) = 0) (h_step_22471 : ¬ (p : ℤ) ∣ eval z V.Δ)
    (hPz : ev (aux_sym_1256.aux_sym_7932 p) _ (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) z) P ≠ 0) :
    ∃ P' ∈ null p (aux_sym_1256.aux_sym_7932 p) 2 (T * auxDef_8252 V + a * (k + 1) + k₁ +
        Fintype.card V.dependent * (4 * auxDef_8252 V) + 1) (V.aux_decl_31 p) τ
        (fun _ => a * γ +
          ((T * auxDef_8252 V + Fintype.card V.dependent * (4 * auxDef_8252 V) : ℕ) : ℝ))
        (fun _ (_ : Unit) => aux_sym_2528 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) (X u) ^ a) 1,
      ev (aux_sym_1256.aux_sym_7932 p) _ (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) z) P' ≠ 0 := by
  have h1 : ∀ l : ι, (0 : ℝ) ≤ (1 : ι → ℝ) l ∧ (1 : ι → ℝ) l ≤ 1 := fun _ => ⟨zero_le_one, le_rfl⟩
  have hpos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨L, h_step_47527⟩ : ∃ L : List V.dependent, L = (Finset.univ : Finset V.dependent).toList :=
    ⟨_, rfl⟩
  have h_step_47667 : (L.length : ℝ) = Fintype.card V.dependent := by
    rw [h_step_47527, Finset.length_toList]
    rfl
  have h_step_27241 : ∀ {ω : ι → ℝ}, (∀ l, 0 ≤ ω l ∧ ω l ≤ 1) →
      V.primeDef_119 p ∈ submoduleDef_45 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) ω (auxDef_8252 V) := by
    intro ω hω
    rw [aux_eq_lem_6560]
    refine aux_lem_10211 p ?_ (aux_mem_lem_1507 (mvpoly_mem_lem_13 p hω V.Δ) p)
    have e : (p : ℝ) * ((V.Δ.totalDegree : ℝ) / p) = V.Δ.totalDegree := by field_simp
    rw [e]
    exact_mod_cast mvpoly_le_lem_254 V
  have h_step_12634 : ∀ i, derivationSumDef_20 p V i (aux_sym_2528 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) (X u) ^ a) = 0 := by
    intro i
    rw [aux_lem_25201, ← pow_mul, mul_comm, pow_mul]
    exact aux_eq_zero_lem_792 p V i _
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ m ∈ Finset.range a,
      P ^ m * (aux_sym_2528 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) (X u) * R) ^ (a - 1 - m) := ⟨_, rfl⟩
  have h_step_15478 : V.primeDef_119 p ^ T * P ^ a =
      aux_sym_2528 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) (X u) ^ a * (V.primeDef_119 p ^ T * R ^ a) +
        S * ∑ i, ∑ j, B i j * (V.aux_decl_31 p i).coeff j := by
    have hg := geom_sum₂_mul P (aux_sym_2528 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) (X u) * R) a
    rw [← hS] at hg
    rw [← hrel]
    linear_combination (-(V.primeDef_119 p ^ T)) * hg
  have h_step_36616 : S ∈ submoduleDef_45 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) 1 (a * (k + 1)) := by
    rw [hS]
    refine Submodule.sum_mem _ fun m hm => ?_
    have hm' : m < a := Finset.mem_range.1 hm
    have hP1 : P ∈ submoduleDef_45 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) 1 (k + 1) :=
      aux_lem_10211 p (by linarith) h_step_13890
    have hxR : aux_sym_2528 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) (X u) * R ∈
        submoduleDef_45 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) 1 (k + 1) :=
      aux_lem_10211 p (by linarith) (aux_sym_3570 (aux_mem_lem_2213 p h1 u) h_step_52766)
    refine aux_lem_10211 p ?_ (aux_sym_3570 (aux_mem_lem_1507 hP1 m) (aux_mem_lem_1507 hxR (a - 1 - m)))
    have hsum : ((m : ℕ) : ℝ) + ((a - 1 - m : ℕ) : ℝ) ≤ a := by
      exact_mod_cast (by omega : m + (a - 1 - m) ≤ a)
    have hk : (0 : ℝ) ≤ k + 1 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hsum hk]
  have hstart : coeffListSumDef p V [] (a * (k + 1) + k₁) (S * ∑ i, ∑ j, B i j * (V.aux_decl_31 p i).coeff j) := by
    refine ⟨fun i => S * B i 0, fun i => S * B i 1, fun _ => 0,
      fun i => ⟨aux_sym_3570 h_step_36616 (hB i 0), aux_sym_3570 h_step_36616 (hB i 1), Submodule.zero_mem _⟩,
      fun i hi => by simp at hi, ?_⟩
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_two]
    have e0 : ((0 : Fin 2) : ℕ) = 0 := rfl
    have e1 : ((1 : Fin 2) : ℕ) = 1 := rfl
    rw [e0, e1]
    ring
  obtain ⟨A', B', C', aux_sym_8921, h_step_37854, hfin⟩ := of_list_lem_25 p V L [] hstart
  have hA : ∀ i, A' i = 0 := fun i => h_step_37854 i (by simp [h_step_47527])
  have h_step_54909 : listDef_92 p V L (V.primeDef_119 p ^ T * P ^ a) =
      aux_sym_2528 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) (X u) ^ a * listDef_92 p V L (V.primeDef_119 p ^ T * R ^ a) +
        ∑ i, ((V.aux_decl_31 p i).coeff 1 * B' i + (V.aux_decl_31 p i).coeff 0 ^ p * C' i) := by
    rw [h_step_15478, eq_of_list_lem_17, eq_of_list_lem_129 p V L h_step_12634, hfin]
    simp [hA]
  have hk : 1 ≤ T * auxDef_8252 V + a * (k + 1) + k₁ +
      Fintype.card V.dependent * (4 * auxDef_8252 V) + 1 := by omega
  have hbound : ∀ x : ℝ, x ≤ a * (k + 1) + k₁ + T * auxDef_8252 V →
      x + L.length * (4 * auxDef_8252 V) ≤ ((T * auxDef_8252 V + a * (k + 1) + k₁ +
        Fintype.card V.dependent * (4 * auxDef_8252 V) + 1 : ℕ) : ℝ) := by
    intro x hx
    rw [h_step_47667]
    push_cast
    linarith
  have hak : (a : ℝ) * k ≤ a * (k + 1) := by nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
  have h_step_13995 : (0 : ℝ) ≤ T * auxDef_8252 V := by positivity
  have hk₁ : (0 : ℝ) ≤ k₁ := by positivity
  have h_step_38688 := mem_of_list_lem_51 p V h1 L (aux_sym_3570 (aux_mem_lem_1507 (h_step_27241 h1) T) (aux_mem_lem_1507 h_step_13890 a))
  have h_step_22320 := mem_of_list_lem_51 p V h1 L (aux_sym_3570 (aux_mem_lem_1507 (h_step_27241 h1) T) (aux_mem_lem_1507 h_step_52766 a))
  have hwt := mem_of_list_lem_51 p V hτ L (aux_sym_3570 (aux_mem_lem_1507 (h_step_27241 hτ) T) (aux_mem_lem_1507 h_step_14665 a))
  refine ⟨listDef_92 p V L (V.primeDef_119 p ^ T * P ^ a), ?_, ?_⟩
  · refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2
      ⟨aux_lem_10211 p (hbound _ (by linarith)) h_step_38688, aux_lem_10211 p (le_of_eq ?_) hwt⟩,
      Submodule.mem_iInf _ |>.2 fun _ => ?_⟩)
    · rw [h_step_47667]
      push_cast
      ring
    · rw [h_step_54909]
      refine Submodule.add_mem _ (Submodule.mul_mem_mul (Submodule.mem_sup_left
        (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
        (aux_lem_10211 p (hbound _ (by linarith)) h_step_22320)) (Submodule.sum_mem _ fun i _ => ?_)
      refine Submodule.add_mem _ (Submodule.mul_mem_mul (Submodule.mem_sup_left
        (Submodule.mem_sup_right (coeff_mem_of_prime_lem p V hk i).1))
        (aux_lem_10211 p (hbound _ (by linarith)) (aux_sym_8921 i).2.1))
        (Submodule.mul_mem_mul (Submodule.mem_sup_left
        (Submodule.mem_sup_right (coeff_mem_of_prime_lem p V hk i).2))
        (aux_lem_10211 p (hbound _ (by linarith)) (aux_sym_8921 i).2.2))
  · rw [eval_of_list_lem p V z hz, map_mul, map_pow, map_pow, aux_eq_lem_6560, map_pow, eval_of_mvpoly_lem_17]
    have h_step_36501 : (eval z V.Δ : aux_sym_1256.aux_sym_7932 p) ≠ 0 := by
      rw [Ne, CharP.intCast_eq_zero_iff (aux_sym_1256.aux_sym_7932 p) p]
      exact h_step_22471
    exact mul_ne_zero (pow_ne_zero _ h_step_36501)
      (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ h_step_36501)) (pow_ne_zero _ hPz))


private theorem aux_sym_6705 {σ : Type} (P : MvPolynomial σ ℤ) (i : σ) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree ha))
  set e : σ →₀ ℕ := a - Finsupp.single i 1 with he
  change ∑ j ∈ e.support, e j ≤ ∑ j ∈ a.support, a j
  calc ∑ j ∈ e.support, e j
      ≤ ∑ j ∈ e.support, a j :=
        Finset.sum_le_sum fun j _ => by rw [he, Finsupp.tsub_apply]; exact Nat.sub_le _ _
    _ ≤ ∑ j ∈ a.support, a j := Finset.sum_le_sum_of_subset Finsupp.support_tsub

private theorem mvpoly_det_le_of_matrix_lem_9 {n σ : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n (MvPolynomial σ ℤ)) {d : ℕ} (hM : ∀ i j, (M i j).totalDegree ≤ d) :
    M.det.totalDegree ≤ Fintype.card n * d := by
  rw [Matrix.det_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun π _ => ?_)
  refine (totalDegree_smul_le _ _).trans ((totalDegree_finsetProd _ _).trans ?_)
  calc ∑ i, (M (π i) i).totalDegree ≤ ∑ _i : n, d := Finset.sum_le_sum fun i _ => hM _ _
    _ = Fintype.card n * d := by simp

private def auxDef_7518 (N : ℕ) : ℕ := 3 * N + N * N

private def auxDef_7271 (N : ℕ) : ℕ := N * auxDef_7518 N + N * (4 * auxDef_7518 N)

private def auxDef_8493 (N a : ℕ) : ℕ := a * (N + 1) + (auxDef_7271 N + N + 1)

section Size

variable {ι : Type} [Fintype ι] [DecidableEq ι] (V : AuxNs426 ι)

private theorem card_le_lem_9 {N : ℕ} (hV : V.AuxNs597 N) :
    Fintype.card V.dependent ≤ N := by
  rw [Fintype.card_coe]
  exact (Finset.card_le_univ _).trans hV.1

private theorem mvpoly_le_lem_226 {N : ℕ} (hV : V.AuxNs597 N) (hΔ : V.Δ ≠ 0)
    (l i : V.dependent) : (mvpolyMatrixDef_6 V l i).totalDegree ≤ N + N * N := by
  have hc : V.Δ = (aux_sym_343 V).det * mvpolyDef_39 V := Classical.choose_spec V.matrix_fld_6
  have aux_sym_6395 : (aux_sym_343 V).det ≠ 0 := fun h => hΔ (by rw [hc, h, zero_mul])
  have h_step_26664 : mvpolyDef_39 V ≠ 0 := fun h => hΔ (by rw [hc, h, mul_zero])
  have h1 : (mvpolyDef_39 V).totalDegree ≤ N := by
    have e := totalDegree_mul_of_isDomain aux_sym_6395 h_step_26664
    rw [← hc] at e
    have := hV.2.2.1
    omega
  have h2 : ((aux_sym_343 V).adjugate l i).totalDegree ≤ N * N := by
    rw [Matrix.adjugate_apply]
    refine (mvpoly_det_le_of_matrix_lem_9 _ (d := N) fun r c => ?_).trans
      (Nat.mul_le_mul_right N (card_le_lem_9 V hV))
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs <;> simp
    · exact (aux_sym_6705 _ _).trans (hV.2.1 r).1
  exact (totalDegree_mul _ _).trans (Nat.add_le_add h1 h2)

private theorem aux_le_lem_6917 {N : ℕ} (hV : V.AuxNs597 N) (hΔ : V.Δ ≠ 0) :
    auxDef_8252 V ≤ auxDef_7518 N := by
  have h1 : ((Finset.univ : Finset V.dependent).sup fun i => (V.eqn i).totalDegree) ≤ N :=
    Finset.sup_le fun i _ => (hV.2.1 i).1
  have h3 : ((Finset.univ : Finset (V.dependent × V.dependent)).sup fun li =>
      (mvpolyMatrixDef_6 V li.1 li.2).totalDegree) ≤ N + N * N :=
    Finset.sup_le fun li _ => mvpoly_le_lem_226 V hV hΔ li.1 li.2
  have h2 := hV.2.2.1
  unfold auxDef_8252 auxDef_7518
  omega

end Size

private theorem of_prime_lem_147 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ φ : Type} (n : ℕ)
    {k k' : ℕ} (hk : k ≤ k') (r : aux_sym_3628 p κ (AuxStruct4 K fun _ : ι => n)) (τ : ι → ℝ) {γ γ' : ℕ → ℝ}
    (hγ : ∀ j, γ j ≤ γ' j) (U : ℕ → φ → AuxStruct4 K fun _ : ι => n) :
    ∀ j, null p K n k r τ γ U j ≤ null p K n k' r τ γ' U j
  | 0 => le_rfl
  | j + 1 => by
    have hle : ∀ {ω : ι → ℝ} {c c' : ℝ}, c ≤ c' →
        submoduleDef_45 p (fun _ : ι => n) K ω c ≤ submoduleDef_45 p (fun _ : ι => n) K ω c' :=
      fun h _ hQ => aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hQ a ha).trans h
    have hk' : submoduleDef_45 p (fun _ : ι => n) K 1 k ≤ submoduleDef_45 p (fun _ : ι => n) K 1 k' :=
      hle (by exact_mod_cast hk)
    have h0 : aux_sym_8787 p K n k r ≤ aux_sym_8787 p K n k' r := by
      unfold aux_sym_8787
      exact Submodule.map_mono (inf_le_inf_left _
        fun _ hQ => aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hQ a ha).trans (by exact_mod_cast hk))
    have ih := of_prime_lem_147 p K n hk r τ hγ U j
    simp only [null]
    exact sup_le_sup ih (inf_le_inf (inf_le_inf hk' (hle (hγ j)))
      (iInf_mono fun f => mul_le_mul' (sup_le_sup (sup_le_sup le_rfl h0) ih) hk'))

private theorem computable_lem_620 : Primrec auxDef_7518 :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.id)
    (Primrec.nat_mul.comp Primrec.id Primrec.id)

private theorem computable_lem_752 : Primrec auxDef_7271 :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp Primrec.id computable_lem_620)
    (Primrec.nat_mul.comp Primrec.id
      (Primrec.nat_mul.comp (Primrec.const 4) computable_lem_620))

private theorem computable_lem_390 : Primrec₂ auxDef_8493 :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp Primrec.snd (Primrec.succ.comp Primrec.fst))
    (Primrec.succ.comp (Primrec.nat_add.comp (computable_lem_752.comp Primrec.fst) Primrec.fst))

theorem aux_lem_30707 : computableDef_100 := by
  refine ⟨auxDef_7271, fun _ => 0, auxDef_8493, computable_lem_752.to_comp, Computable.const 0,
    computable_lem_390.to_comp, ?_⟩
  intro ι _ _ V N k T k₁ hV hk hT hk₁ a _ p _ _ τ hτ u γ P R B h_step_13890 h_step_52766 h_step_14665 hB hrel z hz h_step_22471 hPz
  have hΔ : V.Δ ≠ 0 := fun h => h_step_22471 (by simp [h])
  have hD := aux_le_lem_6917 V hV hΔ
  have hcard := card_le_lem_9 V hV
  have h1 := Nat.mul_le_mul hT hD
  have h2 := Nat.mul_le_mul hcard (Nat.mul_le_mul_left 4 hD)
  have h3 := Nat.mul_le_mul_left a (Nat.add_le_add_right hk 1)
  obtain ⟨P', hP', aux_sym_8036⟩ :=
    card_ne_zero_of_prime_coeff_lem V k T k₁ a p τ hτ u γ P R B h_step_13890 h_step_52766 h_step_14665 hB hrel z hz h_step_22471 hPz
  refine ⟨P', of_prime_lem_147 p (aux_sym_1256.aux_sym_7932 p) 2 ?_ (V.aux_decl_31 p) τ ?_ _ 1 hP', aux_sym_8036⟩
  · unfold auxDef_8493 auxDef_7271
    omega
  · intro _
    have hC : T * auxDef_8252 V + Fintype.card V.dependent * (4 * auxDef_8252 V) ≤
        auxDef_7271 N := by
      unfold auxDef_7271
      omega
    have hC' : ((T * auxDef_8252 V + Fintype.card V.dependent * (4 * auxDef_8252 V) : ℕ) : ℝ) ≤
        auxDef_7271 N := by exact_mod_cast hC
    linarith

end aux_sym_5167.aux_sym_6953
