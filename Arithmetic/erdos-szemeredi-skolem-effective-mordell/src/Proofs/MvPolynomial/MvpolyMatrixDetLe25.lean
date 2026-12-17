module
public import Proofs.MvPolynomial.MvpolyMatrixDet82
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs2876
open MvPolynomial aux_sym_5167.V.aux_sym_7037 Fintype Matrix
open scoped Nat

section AuxNs1834
variable {R C : Type} [Fintype R] [Fintype C]

theorem card_le_lem_307 {ι : Type} [Fintype ι] (u v : ι → ℤ) {X Y : ℤ} (hu : ∀ i, |u i| ≤ X)
    (aux_sym_6589 : ∀ i, |v i| ≤ Y) : |u ⬝ᵥ v| ≤ card ι * (X * Y) := by
  calc |u ⬝ᵥ v| ≤ ∑ i, |u i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, X * Y := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]; exact mul_le_mul (hu i) (aux_sym_6589 i) (abs_nonneg _) ((abs_nonneg _).trans (hu i))
    _ = card ι * (X * Y) := by simp [Finset.card_univ]

theorem aux_lem_27961 (M : Matrix R C ℤ) (c : R → ℤ) {r n B : ℕ} (hr : card R ≤ r) (hn : card C ≤ n)
    (hM : ∀ i j, (M i j).natAbs ≤ B) (hc : ∀ i, (c i).natAbs ≤ B)
    (h_step_2799 : ∃ v : C → ℚ, M.map (Int.castRingHom ℚ) *ᵥ v = Int.castRingHom ℚ ∘ c) :
    ∃ (N : ℕ) (w : C → ℤ), 0 < N ∧ N ≤ n ! * (r * B * B + 1) ^ n ∧
      (∀ j, (w j).natAbs ≤ n * (n * (n ! * (r * B * B + 1) ^ n * (r * B * B + 1)))) ∧
      M *ᵥ w = (N : ℤ) • c := by
  classical
  obtain ⟨v, aux_sym_6589⟩ := h_step_2799
  set f := Int.castRingHom ℚ with hf
  let col : C → R → ℚ := fun j i => f (M i j)
  obtain ⟨κ, a, ha, h_step_26873, hli⟩ := exists_linearIndependent' ℚ col
  have : Finite κ := Finite.of_injective a ha
  let _ : Fintype κ := Fintype.ofFinite κ
  have hκ : card κ ≤ n := (Fintype.card_le_of_injective a ha).trans hn
  let Q : Matrix C κ ℤ := Matrix.of fun j s => if a s = j then 1 else 0
  let P : Matrix R κ ℤ := M * Q
  have hP : ∀ i s, P i s = M i (a s) := by
    intro i s; simp [P, Q, Matrix.mul_apply]
  let Γ : Matrix κ κ ℤ := Pᵀ * P
  have aux_sym_6487 : ∀ {X Y : Type} [Fintype Y] (A : Matrix X Y ℤ) (u : Y → ℤ),
      f ∘ (A *ᵥ u) = A.map f *ᵥ (f ∘ u) := fun A u => funext fun i => RingHom.map_mulVec f A u i
  have h_step_22448 : ∀ u : κ → ℚ, P.map f *ᵥ u = ∑ s, u s • col (a s) := by
    intro u; ext i; simp [mulVec, dotProduct, Finset.sum_apply, hP, col, mul_comm]
  have h_step_34405 : M.map f *ᵥ v = ∑ j, v j • col j := by
    ext i; simp [mulVec, dotProduct, Finset.sum_apply, col, mul_comm]
  obtain ⟨y, hy⟩ : ∃ y : κ → ℚ, P.map f *ᵥ y = f ∘ c := by
    have hmem : f ∘ c ∈ Submodule.span ℚ (Set.range (col ∘ a)) := by
      rw [h_step_26873, ← aux_sym_6589, h_step_34405]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    obtain ⟨y, hy⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hmem
    exact ⟨y, by rw [h_step_22448]; exact hy⟩
  have hΓ : Γ.map f = (P.map f)ᵀ * P.map f := by simp [Γ, Matrix.map_mul, Matrix.transpose_map]
  have h_step_1412 : (Γ.map f).det = f Γ.det := by rw [RingHom.map_det]; rfl
  have aux_sym_6395 : Γ.det ≠ 0 := by
    intro h0
    have h_step_51736 : (Γ.map f).det = 0 := by rw [h_step_1412, h0, map_zero]
    obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h_step_51736
    have h_step_32599 : P.map f *ᵥ u = 0 := by
      have h1 : (P.map f *ᵥ u) ⬝ᵥ (P.map f *ᵥ u) = 0 := by
        have h2 : u ⬝ᵥ (Γ.map f *ᵥ u) = 0 := by rw [hu, dotProduct_zero]
        rwa [hΓ, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] at h2
      exact dotProduct_self_eq_zero.1 h1
    rw [h_step_22448] at h_step_32599
    exact hu0 (funext (Fintype.linearIndependent_iff.1 hli u h_step_32599))
  let ws : κ → ℤ := Γ.adjugate *ᵥ (Pᵀ *ᵥ c)
  have hadj : Γ.adjugate.map f = (Γ.map f).adjugate := RingHom.map_adjugate f Γ
  have h_step_32634 : f ∘ ws = f Γ.det • y := by
    rw [aux_sym_6487, aux_sym_6487, hadj, Matrix.transpose_map, ← hy, mulVec_mulVec y (P.map f)ᵀ, ← hΓ, mulVec_mulVec,
      adjugate_mul, smul_mulVec, one_mulVec, h_step_1412]
  have hws : P *ᵥ ws = Γ.det • c := by
    have h1 : f ∘ (P *ᵥ ws) = f ∘ (Γ.det • c) := by
      rw [aux_sym_6487, h_step_32634, mulVec_smul, hy]
      ext i; simp
    funext i
    exact Int.cast_injective (congrFun h1 i)
  set E : ℕ := r * B * B + 1 with hE
  have habs : ∀ {x : ℤ} {b : ℕ}, x.natAbs ≤ b → |x| ≤ (b : ℤ) := fun h => by
    rw [Int.abs_eq_natAbs]; exact_mod_cast h
  have aux_sym_1276 : ∀ {x : ℤ} {b : ℕ}, |x| ≤ (b : ℤ) → x.natAbs ≤ b := fun h => by
    rw [Int.abs_eq_natAbs] at h; exact_mod_cast h
  have h_step_50503 : ∀ i s, |P i s| ≤ (B : ℤ) := fun i s => by rw [hP]; exact habs (hM _ _)
  have h_step_44496 : (card R : ℤ) * ((B : ℤ) * B) ≤ E := by
    have : (card R : ℤ) ≤ r := by exact_mod_cast hr
    push_cast [hE]; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℤ) B) (Nat.cast_nonneg (α := ℤ) B)]
  have h_step_32453 : ∀ s t, |Γ s t| ≤ (E : ℤ) := fun s t => by
    change |(Pᵀ * P) s t| ≤ _
    rw [Matrix.mul_apply']
    exact (card_le_lem_307 _ _ (fun i => h_step_50503 i s) (fun i => h_step_50503 i t)).trans h_step_44496
  have h_step_42857 : ∀ s, |(Pᵀ *ᵥ c) s| ≤ (E : ℤ) := fun s =>
    (card_le_lem_307 (fun i => P i s) c (fun i => h_step_50503 i s) (fun i => habs (hc i))).trans h_step_44496
  have aux_sym_4735 : (1 : ℤ) ≤ E := by rw [hE]; exact_mod_cast Nat.le_add_left 1 _
  have h_step_24698 : ∀ X : Matrix κ κ ℤ, (∀ s t, |X s t| ≤ E) → |X.det| ≤ ((n ! * E ^ n : ℕ) : ℤ) := by
    intro X hX
    refine (Matrix.det_le (abv := AbsoluteValue.abs) hX).trans ?_
    rw [nsmul_eq_mul]; push_cast
    exact mul_le_mul (by exact_mod_cast Nat.factorial_le hκ) (pow_le_pow_right₀ aux_sym_4735 hκ) (by positivity)
      (by positivity)
  have h_step_4806 : ∀ s t, |Γ.adjugate s t| ≤ ((n ! * E ^ n : ℕ) : ℤ) := by
    intro s t
    rw [adjugate_apply]
    refine h_step_24698 _ fun i j => ?_
    rcases eq_or_ne i t with rfl | hi
    · rw [updateRow_self]
      rcases eq_or_ne j s with rfl | hj
      · simpa using aux_sym_4735
      · simp [hj]
    · rw [updateRow_ne hi]; exact h_step_32453 i j
  have h_step_35952 : ∀ s, |ws s| ≤ ((n * (n ! * E ^ n * E) : ℕ) : ℤ) := fun s => by
    refine (card_le_lem_307 (fun t => Γ.adjugate s t) _ (h_step_4806 s) h_step_42857).trans ?_
    have : (card κ : ℤ) ≤ n := by exact_mod_cast hκ
    push_cast
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hwb : ∀ j, |(Q *ᵥ ws) j| ≤ ((n * (n * (n ! * E ^ n * E)) : ℕ) : ℤ) := fun j => by
    refine (card_le_lem_307 (fun s => Q j s) ws (X := 1) (fun s => ?_) h_step_35952).trans ?_
    · simp only [Q, of_apply]; split_ifs <;> simp
    · have : (card κ : ℤ) ≤ n := by exact_mod_cast hκ
      push_cast
      rw [one_mul]
      exact mul_le_mul_of_nonneg_right this (by positivity)
  refine ⟨Γ.det.natAbs, Γ.det.sign • (Q *ᵥ ws), Int.natAbs_pos.2 aux_sym_6395, aux_sym_1276 (h_step_24698 Γ h_step_32453), fun j => ?_, ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, Int.natAbs_mul, Int.natAbs_sign_of_ne_zero aux_sym_6395, one_mul]
    exact aux_sym_1276 (hwb j)
  · rw [mulVec_smul, mulVec_mulVec, hws, smul_smul, Int.sign_mul_self_eq_natAbs]
end AuxNs1834

theorem sum_le_lem_367 {σ : Type} (d : σ →₀ ℕ) (i : σ) : d i ≤ d.sum fun _ e => e := by
  classical
  by_cases hi : i ∈ d.support
  · exact Finset.single_le_sum (f := fun i => d i) (fun _ _ => Nat.zero_le _) hi
  · simp [Finsupp.notMem_support_iff.1 hi]

section h_step_40932
variable {σ : Type} [Fintype σ]

open Classical in
def finsetFinsuppDef_4 (σ : Type) [Fintype σ] (k : ℕ) : Finset (σ →₀ ℕ) :=
  (Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ : σ => k)).filter fun d => (d.sum fun _ e => e) ≤ k

theorem sum_iff_lem_18 {k : ℕ} {d : σ →₀ ℕ} : d ∈ finsetFinsuppDef_4 σ k ↔ (d.sum fun _ e => e) ≤ k := by
  simp only [finsetFinsuppDef_4, Finset.mem_filter, Finset.mem_Iic, and_iff_right_iff_imp]
  intro h
  rw [Finsupp.le_def]
  intro i
  simpa using (sum_le_lem_367 d i).trans h

theorem card_le_lem_66 (k : ℕ) : (finsetFinsuppDef_4 σ k).card ≤ (k + 1) ^ card σ := by
  classical
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finsupp.card_Iic]
  calc _ ≤ (k + 1) ^ (Finsupp.equivFunOnFinite.symm fun _ : σ => k).support.card :=
        Finset.prod_le_pow_card _ _ _ fun i _ => by simp
    _ ≤ (k + 1) ^ card σ := Nat.pow_le_pow_right (Nat.succ_pos _) (Finset.card_le_univ _)

variable {R : Type} [CommRing R] {μ ι : Type}

def auxDef_48 (A : Matrix μ ι (MvPolynomial σ R)) (D E : ℕ) :
    Matrix (μ × finsetFinsuppDef_4 σ E) (ι × finsetFinsuppDef_4 σ D) R :=
  Matrix.of fun p q => if (q.2 : σ →₀ ℕ) ≤ p.2 then (A p.1 q.1).coeff (p.2 - q.2) else 0

def sumDef_150 (D : ℕ) (w : ι × finsetFinsuppDef_4 σ D → R) : ι → MvPolynomial σ R :=
  fun i => ∑ d : finsetFinsuppDef_4 σ D, monomial (d : σ →₀ ℕ) (w (i, d))

theorem aux_sym_4676 (D : ℕ) (w : ι × finsetFinsuppDef_4 σ D → R) (i : ι) (d : σ →₀ ℕ) :
    (sumDef_150 D w i).coeff d = if h : d ∈ finsetFinsuppDef_4 σ D then w (i, ⟨d, h⟩) else 0 := by
  classical
  simp only [sumDef_150, coeff_sum, coeff_monomial]
  split_ifs with h
  · rw [Fintype.sum_eq_single ⟨d, h⟩]
    · simp
    · intro d' hd'
      have : (d' : σ →₀ ℕ) ≠ d := fun e => hd' (Subtype.ext e)
      simp [this]
  · refine Finset.sum_eq_zero fun d' _ => ?_
    have : (d' : σ →₀ ℕ) ≠ d := fun e => h (e ▸ d'.2)
    simp [this]

theorem mvpoly_le_lem_297 (D : ℕ) (w : ι × finsetFinsuppDef_4 σ D → R) (i : ι) :
    (sumDef_150 D w i).totalDegree ≤ D :=
  totalDegree_finsetSum_le fun d _ => (totalDegree_monomial_le _ _).trans (sum_iff_lem_18.1 d.2)

theorem coeff_lem_64 (D : ℕ) (x : ι → MvPolynomial σ R) (hx : ∀ i, (x i).totalDegree ≤ D) :
    sumDef_150 D (fun q => (x q.1).coeff q.2) = x := by
  funext i
  ext d
  rw [aux_sym_4676]
  split_ifs with h
  · rfl
  · refine (coeff_eq_zero_of_totalDegree_lt ((hx i).trans_lt ?_)).symm
    rw [sum_iff_lem_18, not_le] at h
    exact h

theorem coeff_eq_of_mvpoly_matrix_lem [Fintype ι] (A : Matrix μ ι (MvPolynomial σ R)) (D E : ℕ) (w : ι × finsetFinsuppDef_4 σ D → R)
    (m : μ) (e : finsetFinsuppDef_4 σ E) : ((A *ᵥ sumDef_150 D w) m).coeff e = (auxDef_48 A D E *ᵥ w) (m, e) := by
  simp [mulVec, dotProduct, sumDef_150, Finset.mul_sum, coeff_mul_monomial', auxDef_48,
    Fintype.sum_prod_type]

theorem eq_of_mvpoly_matrix_lem_28 {S : Type} [CommRing S] (f : R →+* S) (A : Matrix μ ι (MvPolynomial σ R)) (D E : ℕ) :
    auxDef_48 (A.map (map f)) D E = (auxDef_48 A D E).map f := by
  ext p q
  simp only [auxDef_48, of_apply, map_apply, coeff_map]
  split_ifs <;> simp

end h_step_40932

theorem coeff_le_of_mvpoly_lem_32 {σ : Type} {g : ℕ} {p : MvPolynomial σ ℤ} (h : aux_sym_388 g p) (a : σ →₀ ℕ) :
    (p.coeff a).natAbs ≤ 2 ^ g := by
  classical
  by_cases ha : a ∈ p.support
  · exact (Finset.single_le_sum (f := fun a => (p.coeff a).natAbs) (fun _ _ => Nat.zero_le _) ha).trans h.2
  · simp [notMem_support_iff.1 ha]

theorem aux_le_lem_7862 {G G' : ℕ → ℕ} (hL : Lift G G') {g β D P Q E : ℕ} (hβ : β ≤ G g) (hD : D = g + β)
    (hP : P = (D + g + 1) ^ g) (hQ : Q = g * P) (hE : E = Q * 2 ^ g * 2 ^ g + 1) :
    D ≤ G' g ∧ Q ! * E ^ Q ≤ G' g ∧ P * (Q * (Q * (Q ! * E ^ Q * E))) ≤ G' g := by
  subst hD hP hQ hE
  have h := hL.1
  have h0 : g ≤ G^[0] g := le_rfl
  have h1 : β ≤ G^[1] g := by simpa using hβ
  have aux_sym_8433 : g + β ≤ G^[2] g := h.aux_sym_266 (h.up h0 (by norm_num)) h1
  have aux_sym_3753 : 1 ≤ G^[2] g := le_trans (by norm_num) (h.aux_le_lem_4309 g)
  have h_step_5815 : g + β + g ≤ G^[3] g := h.aux_sym_266 aux_sym_8433 (h.up h0 (by norm_num))
  have h_step_16245 : g + β + g + 1 ≤ G^[4] g := h.aux_sym_266 h_step_5815 (h.up aux_sym_3753 (by norm_num))
  have h_step_25930 : (g + β + g + 1) ^ g ≤ G^[5] g := h.aux_sym_32 h_step_16245 (h.up h0 (by norm_num))
  have h_step_33621 : g * (g + β + g + 1) ^ g ≤ G^[6] g := h.aux_sym_351 (h.up h0 (by norm_num)) h_step_25930
  have hB : 2 ^ g ≤ G^[1] g := h.aux_sym_1341 h0
  have h7 := h.aux_sym_351 h_step_33621 (h.up hB (by norm_num))
  have h_step_21241 := h.aux_sym_351 h7 (h.up hB (by norm_num))
  have h_step_53678 := h.aux_sym_266 h_step_21241 (h.up aux_sym_3753 (by norm_num))
  have hF := h.aux_le_lem_55 h_step_33621
  have h_step_4984 := h.aux_sym_32 h_step_53678 (h.up h_step_33621 (by norm_num))
  have hN := h.aux_sym_351 (h.up hF (by norm_num)) h_step_4984
  have h12 := h.aux_sym_351 hN (h.up h_step_53678 (by norm_num))
  have h13 := h.aux_sym_351 (h.up h_step_33621 (by norm_num)) h12
  have h_step_24143 := h.aux_sym_351 (h.up h_step_33621 (by norm_num)) h13
  have h_step_8262 := h.aux_sym_351 (h.up h_step_25930 (by norm_num)) h_step_24143
  exact ⟨hL.le aux_sym_8433 (by norm_num), hL.le hN (by norm_num), hL.le h_step_8262 (by norm_num)⟩

theorem aux_sym_8441 : auxDef_12706 := by
  intro hH G G' hL h_step_28045 g σ μ ι _ _ _ A b hA hb h_step_2799
  classical
  obtain ⟨hcard, h_step_51502⟩ := hA
  have aux_sym_5060 : ∀ p : MvPolynomial σ ℤ, (aux_sym_1546 ℚ p).totalDegree ≤ p.totalDegree := fun p =>
    Finset.sup_mono (support_map_subset (Int.castRingHom ℚ) p)
  have hβ : auxDef_8252 (card σ) g ≤ G g := h_step_28045 _ _ (by omega)
  obtain ⟨x, hx⟩ := h_step_2799
  obtain ⟨x', h_step_2136, h_step_23631⟩ := (hH g ℚ σ μ ι (A.map (aux_sym_1546 ℚ)) (by omega)
    (fun m i => (aux_sym_5060 _).trans (h_step_51502 m i).1)).2 x g fun m => by
      rw [hx]; exact (aux_sym_5060 _).trans (hb m).1
  obtain ⟨D, hD⟩ : ∃ D, D = g + auxDef_8252 (card σ) g := ⟨_, rfl⟩
  rw [← hD] at h_step_23631
  obtain ⟨P, hP⟩ : ∃ P, P = (D + g + 1) ^ g := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = g * P := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = Q * 2 ^ g * 2 ^ g + 1 := ⟨_, rfl⟩
  obtain ⟨h_step_19628, h_step_41110, h_step_49971⟩ := aux_le_lem_7862 hL hβ hD hP hQ hE
  have h_step_32987 : ∀ k ≤ D + g, card (finsetFinsuppDef_4 σ k) ≤ P := fun k hk => by
    rw [Fintype.card_coe, hP]
    exact (card_le_lem_66 k).trans ((Nat.pow_le_pow_left (show k + 1 ≤ D + g + 1 by omega) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))
  let c : μ × finsetFinsuppDef_4 σ (D + g) → ℤ := fun p => (b p.1).coeff p.2
  obtain ⟨N, w, aux_sym_6804, hN, hw, h_step_49038⟩ := aux_lem_27961 (auxDef_48 A D (D + g)) c (r := Q) (n := Q)
    (B := 2 ^ g) (by rw [Fintype.card_prod, hQ]; exact Nat.mul_le_mul (by omega) (h_step_32987 _ le_rfl))
    (by rw [Fintype.card_prod, hQ]; exact Nat.mul_le_mul (by omega) (h_step_32987 _ (by omega)))
    (fun p q => by
      simp only [auxDef_48, of_apply]
      split_ifs
      · exact coeff_le_of_mvpoly_lem_32 (h_step_51502 _ _) _
      · simp)
    (fun p => coeff_le_of_mvpoly_lem_32 (hb _) _)
    ⟨fun q => (x' q.1).coeff q.2, by
      ext ⟨m, e⟩
      rw [← eq_of_mvpoly_matrix_lem_28, ← coeff_eq_of_mvpoly_matrix_lem, coeff_lem_64 D x' h_step_23631, h_step_2136, hx]
      simp [c, coeff_map]⟩
  simp only [← hE] at hN hw
  refine ⟨N, sumDef_150 D w, aux_sym_6804, h_step_41110.trans' hN, fun i => ⟨(mvpoly_le_lem_297 D w i).trans h_step_19628, ?_⟩, ?_⟩
  · have hsub : (sumDef_150 D w i).support ⊆ finsetFinsuppDef_4 σ D := fun d hd => by
      rw [mem_support_iff, aux_sym_4676] at hd
      by_contra h
      exact hd (by simp [h])
    calc ∑ a ∈ (sumDef_150 D w i).support, ((sumDef_150 D w i).coeff a).natAbs
        ≤ ∑ a ∈ finsetFinsuppDef_4 σ D, ((sumDef_150 D w i).coeff a).natAbs :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
      _ ≤ ∑ _a ∈ finsetFinsuppDef_4 σ D, Q * (Q * (Q ! * E ^ Q * E)) :=
          Finset.sum_le_sum fun a ha => by simp only [aux_sym_4676, ha, ↓reduceDIte]; exact hw _
      _ ≤ P * (Q * (Q * (Q ! * E ^ Q * E))) := by
          rw [Finset.sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right _ (by simpa using h_step_32987 D (by omega))
      _ ≤ G' g := h_step_49971
      _ ≤ 2 ^ G' g := (G' g).lt_two_pow_self.le
  · funext m
    ext e
    by_cases he : e ∈ finsetFinsuppDef_4 σ (D + g)
    · rw [coeff_eq_of_mvpoly_matrix_lem A D (D + g) w m ⟨e, he⟩, h_step_49038]
      rw [Pi.smul_apply, Pi.smul_apply, coeff_smul]
      simp [c]
    · have hlt : D + g < ∑ i ∈ e.support, e i := by
        rw [sum_iff_lem_18, not_le] at he
        exact he
      have hAx : ((A *ᵥ sumDef_150 D w) m).totalDegree ≤ D + g :=
        totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans (by
          have := (h_step_51502 m i).1
          have := mvpoly_le_lem_297 D w i
          beta_reduce
          omega)
      rw [coeff_eq_zero_of_totalDegree_lt (hAx.trans_lt hlt), Pi.smul_apply, coeff_smul,
        coeff_eq_zero_of_totalDegree_lt (((hb m).1.trans (by omega)).trans_lt hlt), smul_zero]

end aux_sym_5167.AuxNs2876
