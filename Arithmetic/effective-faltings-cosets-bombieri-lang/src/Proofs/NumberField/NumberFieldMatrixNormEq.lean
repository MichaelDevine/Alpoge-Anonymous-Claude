module
public import Proofs.NumberField.NumberFieldPlaceNormEq4
public import Proofs.NumberField.NumberFieldMvpolyFinset10
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416
open aux_sym_4157 NumberField Height Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.AuxNs1934.AuxNs228 aux_sym_5167.V.aux_sym_956 AuxNs4790
open AuxNs6351


section Value
variable {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F)

private theorem aux_sym_6400 {a : K} (ha : a ∈ z.A) : z.val a = z.φ ⟨a, ha⟩ := by
  unfold AuxStruct13.val
  simp only [ha, ↓reduceDIte]

private theorem aux_sym_290 : z.val 0 = 0 := by
  rw [aux_sym_6400 z z.A.zero_mem]
  exact map_zero z.φ

private theorem aux_lem_530 {a c : K} (ha : a ∈ z.A) (hc : c ∈ z.A) : z.val (a + c) = z.val a + z.val c := by
  rw [aux_sym_6400 z ha, aux_sym_6400 z hc, aux_sym_6400 z (z.A.add_mem ha hc)]
  exact map_add z.φ ⟨a, ha⟩ ⟨c, hc⟩

private theorem aux_lem_585 {a c : K} (ha : a ∈ z.A) (hc : c ∈ z.A) : z.val (a * c) = z.val a * z.val c := by
  rw [aux_sym_6400 z ha, aux_sym_6400 z hc, aux_sym_6400 z (z.A.mul_mem ha hc)]
  exact map_mul z.φ ⟨a, ha⟩ ⟨c, hc⟩

private theorem aux_lem_319 : z.val 1 = 1 := by
  rw [aux_sym_6400 z z.A.one_mem]
  exact map_one z.φ

private theorem aux_lem_14696 {ι : Type} [Fintype ι] (f : ι → K) (hf : ∀ i, f i ∈ z.A) :
    z.val (∏ i, f i) = ∏ i, z.val (f i) := by
  have h1 : ((∏ i, (⟨f i, hf i⟩ : z.A) : z.A) : K) = ∏ i, f i := by simp
  rw [← h1, aux_sym_6400 z (SetLike.coe_mem _), Subtype.coe_eta, map_prod]
  exact Finset.prod_congr rfl fun i _ => (aux_sym_6400 z (hf i)).symm

end Value

section Norms
variable (hL : AuxNs1230) {F : Type} [Field F] [NumberField F] (w : aux_sym_9762 F)
include hL

private theorem norm_prod_eq_lem {ι : Type} [Fintype ι] (f : ι → F) : w.norm (∏ i, f i) = ∏ i, w.norm (f i) := by
  have h0 : w.norm 1 ≠ 0 := fun h => one_ne_zero ((((hL F).1 w 1 1).2.2.2.1).1 h)
  have h1 : w.norm 1 = 1 := by
    have h := ((hL F).1 w 1 1).1
    rw [one_mul] at h
    exact mul_left_cancel₀ h0 (h.symm.trans (mul_one _).symm)
  let φ : F →* ℝ := { toFun := w.norm, map_one' := h1, map_mul' := fun x y => ((hL F).1 w x y).1 }
  exact map_prod φ f Finset.univ

private theorem aux_le_lem_6726 {N N' : ℕ+} (h : (N : ℕ) ∣ N') : w.bound N ≤ w.bound N' := by
  obtain ⟨m, hm⟩ := h
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hm
  have he : N' = N * ⟨m, hm0⟩ := PNat.eq hm
  rw [he, ((hL F).2.1 w N ⟨m, hm0⟩).2.1]
  exact le_mul_of_one_le_right (zero_le_one.trans ((hL F).2.1 w N 1).1) ((hL F).2.1 w ⟨m, hm0⟩ 1).1

end Norms

private theorem aux_lem_20107 (g k : ℕ) : g.factorial ^ k ∣ (k * g).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (mul_dvd_mul_right ih _).trans (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

private theorem prod_eq_lem_31 (P : Pair) (u : Fin P.n → P.K) (hu : ∀ i, u i ≠ 0) :
    P.aux_sym_10671 u * ∏ i, u i = aux_sym_211 P.aux_sym_1508 u := by
  have h : (Matrix.of fun i j => P.aux_sym_1508 j (u i)) = Matrix.of fun i j => u i * (P.aux_sym_1508 j (u i) / u i) := by
    ext i j
    simp [mul_div_cancel₀ _ (hu i)]
  have h' := Matrix.det_mul_column u (Matrix.of fun i j => P.aux_sym_1508 j (u i) / u i)
  simp only [Matrix.of_apply] at h'
  rw [aux_sym_211, h, h', Pair.aux_sym_10671, mul_comm]

theorem aux_lem_10577 : AuxNs6351 := by
  intro hL G G' hG hS hT g P T s t b hP hD hs ht hb hO F _ _ z w hz aux_sym_7917
  obtain ⟨h_step_14620, h_step_9688, hsum, hbs, aux_sym_1270, h_step_45126⟩ := aux_decl_373 hG hS hP hD hs ht hb
  set g₁ := G^[3] g
  have h_step_34859 : g ≤ g₁ := hG.1.aux_sym_582 3 g
  have h_step_35149 : G g₁ ≤ G' g := by omega
  have hgen : auxDef_12161 (G g₁) (auxDef_4941 P T hP.2.1).y z := fun f hf =>
    hz f ((show aux_sym_9536 (G g₁) (P.x ∘ T) f from hf).elim fun H hH =>
      ⟨H, hH.1, ⟨hH.2.1.1.trans h_step_35149, hH.2.1.2.trans (Nat.pow_le_pow_right (by norm_num) h_step_35149)⟩, hH.2.2⟩)
  have h_step_54354 : ∀ j, w.norm (z.val (t j)) ≤ w.bound (aux_decl_18 g₁) := fun j =>
    (aux_sym_7917 j).trans (aux_le_lem_6726 hL w (by simpa [aux_decl_18] using Nat.factorial_dvd_factorial h_step_34859))
  obtain ⟨I, hI⟩ := hT (auxDef_4941 P T hP.2.1) g₁ (Fin s) (Fin P.n → Fin s) t _ h_step_14620 h_step_9688 hO F z w hgen h_step_54354
  set J := aux_sym_211 P.aux_sym_1508 (t ∘ I) with aux_sym_5952
  set y : Fin P.n → F := fun i => z.val (t (I i))
  have aux_sym_2961 := (hL F).1 w
  have aux_sym_7560 := (hL F).2.1 w
  have h_step_11398 : b ∈ z.A := hz b hbs
  have htA : ∀ j, t j ∈ z.A := fun j => hz _ (aux_sym_1270 j)
  have h_step_46070 : J ∈ z.A := hz _ (h_step_45126 I ∅).2.1
  have h_step_47458 : 1 ≤ w.bound (aux_decl_18 (G g₁)) * w.norm (z.val b * z.val J) := by
    rw [← aux_lem_585 z h_step_11398 h_step_46070]
    exact hI
  have h_step_9589 : z.val b * z.val J ≠ 0 := fun h0 => by
    rw [h0, ((aux_sym_2961 0 0).2.2.2.1).2 rfl, mul_zero] at h_step_47458
    exact absurd h_step_47458 (by norm_num)
  have hzJ : z.val J ≠ 0 := right_ne_zero_of_mul h_step_9589
  have h_step_35628 : J ≠ 0 := fun h0 => hzJ (by rw [h0, aux_sym_290])
  have aux_sym_9449 : ∀ i, t (I i) ≠ 0 := fun i h0 => h_step_35628 (Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [h0])
  have h_step_46586 : P.aux_sym_10671 (t ∘ I) ∈ z.A := by
    have h := (h_step_45126 I ∅).2.2
    have he : shift t I ∅ = t ∘ I := funext fun i => by simp [shift]
    rw [he] at h
    exact hz _ h
  have hy0 : ∀ i, y i ≠ 0 := by
    have aux_sym_8200 : z.val J = z.val (P.aux_sym_10671 (t ∘ I)) * ∏ i, y i := by
      have h_step_47421 : (∏ i, (t ∘ I) i) ∈ z.A := z.A.prod_mem fun i _ => htA (I i)
      rw [aux_sym_5952, ← prod_eq_lem_31 P (t ∘ I) aux_sym_9449, aux_lem_585 z h_step_46586 h_step_47421,
        aux_lem_14696 z (t ∘ I) fun i => htA _]
      rfl
    have h := hzJ
    rw [aux_sym_8200] at h
    exact fun i => Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h) i (Finset.mem_univ i)
  obtain ⟨S, hS1, hS2⟩ := aux_lem_3381 hL w y (z.val J) (z.val b) (aux_decl_18 g) (aux_decl_18 (G g₁))
    (fun i => aux_sym_7917 (I i)) hy0 h_step_47458
  set u := shift t I S with hu
  have h_step_33724 : ∀ i, u i ∈ z.A := fun i => hz _ ((h_step_45126 I S).1 i)
  have aux_sym_1515 : ∀ i, z.val (u i) = if i ∈ S then 1 + y i else y i := by
    intro i
    simp only [hu, shift]
    split_ifs
    · rw [aux_lem_530 z z.A.one_mem (htA _), aux_lem_319]
    · rfl
  have hu0 : ∀ i, u i ≠ 0 := by
    intro i h0
    have h := aux_sym_1515 i
    rw [h0, aux_sym_290] at h
    split_ifs at h with hi
    · exact hS1 i hi h.symm
    · exact hy0 i h.symm
  have h_step_4656 : aux_sym_211 P.aux_sym_1508 u = J := by
    rw [aux_sym_5952, aux_sym_211, aux_sym_211]
    congr 1
    ext i j
    simp only [Matrix.of_apply, hu, shift, Function.comp_apply]
    split_ifs <;> simp
  have h_step_2030 : P.aux_sym_10671 u * ∏ i, u i = J := (prod_eq_lem_31 P u hu0).trans h_step_4656
  have h_step_46413 : P.aux_sym_10671 u ≠ 0 := fun h0 => h_step_35628 (by rw [← h_step_2030, h0, zero_mul])
  have h_step_28117 : P.aux_sym_10671 u ∈ z.A := hz _ (h_step_45126 I S).2.2
  have hzu : ∏ i, z.val (u i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => by
    rw [aux_sym_1515 i]
    split_ifs with hi
    · exact hS1 i hi
    · exact hy0 i
  have h_step_29821 : z.val (P.aux_sym_10671 u) = z.val J / ∏ i, z.val (u i) := by
    rw [eq_div_iff hzu, ← aux_lem_14696 z _ h_step_33724, ← aux_lem_585 z h_step_28117 (z.A.prod_mem fun i _ => h_step_33724 i), h_step_2030]
  have hnorm : w.norm (z.val (P.aux_sym_10671 u)) =
      w.norm (z.val J) / ∏ i, w.norm (if i ∈ S then 1 + y i else y i) := by
    rw [h_step_29821, div_eq_mul_inv, (aux_sym_2961 _ _).1, (aux_sym_2961 _ 0).2.1, norm_prod_eq_lem hL w, ← div_eq_mul_inv]
    simp only [aux_sym_1515]
  have h_step_26064 : normDef_23 w (z.val ∘ u) = normDef_23 w fun i => if i ∈ S then 1 + y i else y i := by
    congr 1
    exact funext aux_sym_1515
  have hdvd : ((aux_decl_18 g ^ (P.n + 1) * aux_decl_18 (G g₁) : ℕ+) : ℕ) ∣ (aux_decl_18 (G' g) : ℕ) := by
    rw [PNat.mul_coe, PNat.pow_coe]
    simp only [aux_decl_18, PNat.mk_coe]
    refine (mul_dvd_mul_right (aux_lem_20107 g (P.n + 1)) _).trans
      ((Nat.factorial_mul_factorial_dvd_factorial_add _ _).trans (Nat.factorial_dvd_factorial ?_))
    linarith
  have hB : Real.log (w.bound (aux_decl_18 g ^ (P.n + 1) * aux_decl_18 (G g₁))) ≤
      Real.log (w.bound (aux_decl_18 (G' g))) :=
    Real.log_le_log (zero_lt_one.trans_le (aux_sym_7560 _ 1).1) (aux_le_lem_6726 hL w hdvd)
  refine ⟨u, (h_step_45126 I S).1, h_step_46413, ?_⟩
  rw [hnorm, h_step_26064]
  linarith

end aux_sym_5167.AuxNs416
