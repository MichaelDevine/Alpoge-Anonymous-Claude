import Proofs.IntermediateField.IntermediateFieldValuationDerivation67

noncomputable section

namespace aux_sym_5167.aux_sym_4461

open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 IntermediateField

namespace AuxNs1121

theorem aux_sym_8994 : aux_sym_9748 (0 : Γ) = 0 := by simp [aux_sym_9748]

theorem aux_eq_lem_2500 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    aux_sym_9748 (u : Γ) = -(ofLex (Multiplicative.toAdd u)).2 := by
  simp [aux_sym_9748]

theorem aux_lem_10182 : aux_sym_9748 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, aux_eq_lem_2500]; simp

theorem aux_lem_10337 (x y : Γ) (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_9748 (x * y) = aux_sym_9748 x + aux_sym_9748 y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul, aux_eq_lem_2500, aux_eq_lem_2500, aux_eq_lem_2500, toAdd_mul]
  simp only [ofLex_add, Prod.snd_add]
  ring

theorem aux_eq_lem_4225 (x : Γ) : aux_sym_9748 x⁻¹ = -aux_sym_9748 x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [aux_sym_8994]
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [← WithZero.coe_inv, aux_eq_lem_2500, aux_eq_lem_2500, toAdd_inv]
  simp only [ofLex_neg, Prod.snd_neg]

theorem aux_lem_17651 {x y : Γ} (hx : 0 ≤ aux_sym_9748 x) (hy : 0 ≤ aux_sym_9748 y) : 0 ≤ aux_sym_9748 (x * y) := by
  rcases eq_or_ne x 0 with rfl | h1
  · simp [aux_sym_8994]
  rcases eq_or_ne y 0 with rfl | h2
  · simp [aux_sym_8994]
  rw [aux_lem_10337 _ _ h1 h2]; omega

theorem aux_lem_30670 {x y : Γ} (hx : aux_sym_9748 x = 0) (hy : aux_sym_9748 y = 0) : aux_sym_9748 (x * y) = 0 := by
  rcases eq_or_ne x 0 with rfl | h1
  · simp [aux_sym_8994]
  rcases eq_or_ne y 0 with rfl | h2
  · simp [aux_sym_8994]
  rw [aux_lem_10337 _ _ h1 h2]; omega

theorem aux_le_lem_10291 {x y : Γ} (hx : 0 ≤ aux_sym_9748 x) (hy : aux_sym_9748 y = 0) : 0 ≤ aux_sym_9748 (x / y) := by
  rw [div_eq_mul_inv]; exact aux_lem_17651 hx (by rw [aux_eq_lem_4225, hy]; simp)

theorem aux_lem_32974 {x y : Γ} (hx : aux_sym_9748 x = 0) (hy : aux_sym_9748 y = 0) : aux_sym_9748 (x / y) = 0 := by
  rw [div_eq_mul_inv]; exact aux_lem_30670 hx (by rw [aux_eq_lem_4225, hy]; simp)

theorem aux_sym_6155 {x : Γ} (hx : 0 ≤ aux_sym_9748 x) (n : ℕ) : 0 ≤ aux_sym_9748 (x ^ n) := by
  induction n with
  | zero => simp [aux_lem_10182]
  | succ n ih => rw [pow_succ]; exact aux_lem_17651 ih hx

theorem aux_lem_16052 {x : Γ} (hx : aux_sym_9748 x = 0) (n : ℕ) : aux_sym_9748 (x ^ n) = 0 := by
  induction n with
  | zero => simp [aux_lem_10182]
  | succ n ih => rw [pow_succ]; exact aux_lem_30670 ih hx

theorem aux_le_lem_522 {x y : Γ} (hx : 0 ≤ aux_sym_9748 x) (hy : 0 ≤ aux_sym_9748 y) : 0 ≤ aux_sym_9748 (max x y) := by
  rcases max_choice x y with h | h <;> rw [h] <;> assumption

theorem aux_lem_22288 {x y : Γ} (hx : aux_sym_9748 x = 0) (hy : aux_sym_9748 y = 0) : aux_sym_9748 (max x y) = 0 := by
  rcases max_choice x y with h | h <;> rw [h] <;> assumption

theorem le_of_finset_lem_15 {ι : Type*} (s : Finset ι) (f : ι → Γ) (h : ∀ i, 0 ≤ aux_sym_9748 (f i)) :
    0 ≤ aux_sym_9748 (s.sup f) :=
  Finset.sup_induction (p := fun γ => 0 ≤ aux_sym_9748 γ) (by show 0 ≤ aux_sym_9748 0; rw [aux_sym_8994])
    (fun _ h1 _ h2 => aux_le_lem_522 h1 h2) (fun i _ => h i)

theorem of_finset_lem_138 {ι : Type*} (s : Finset ι) (f : ι → Γ) (h : ∀ i, aux_sym_9748 (f i) = 0) :
    aux_sym_9748 (s.sup f) = 0 :=
  Finset.sup_induction (p := fun γ => aux_sym_9748 γ = 0) (by show aux_sym_9748 0 = 0; rw [aux_sym_8994])
    (fun _ h1 _ h2 => aux_lem_22288 h1 h2) (fun i _ => h i)

theorem aux_le_lem_8153 {x : Γ} (h : aux_sym_9748 x = 0) : 0 ≤ aux_sym_9748 x := h.ge


section alg
variable {K F : Type} [Field K] [Field F] [Algebra K F]

def U (R : Subalgebra K F) (g : F) : Prop := g ∈ R ∧ g⁻¹ ∈ R

variable {R : Subalgebra K F}

theorem aux_lem_11927 {x y : F} (hx : U R x) (hy : U R y) : U R (x * y) :=
  ⟨mul_mem hx.1 hy.1, by rw [mul_inv]; exact mul_mem hx.2 hy.2⟩

theorem aux_lem_11867 {x : F} (hx : U R x) : U R x⁻¹ := ⟨hx.2, by rw [inv_inv]; exact hx.1⟩

theorem aux_lem_8715 {x y : F} (hx : U R x) (hy : U R y) : U R (x / y) := by
  rw [div_eq_mul_inv]; exact aux_lem_11927 hx (aux_lem_11867 hy)

theorem aux_lem_13005 {x : F} (hx : U R x) (n : ℕ) : U R (x ^ n) :=
  ⟨pow_mem hx.1 n, by rw [← inv_pow]; exact pow_mem hx.2 n⟩

theorem aux_lem_21694 {x : F} (hx : U R x) : U R (-x) :=
  ⟨neg_mem hx.1, by rw [inv_neg]; exact neg_mem hx.2⟩

theorem alg_hom_lem_80 (c : K) : U R (algebraMap K F c) :=
  ⟨R.algebraMap_mem c, by rw [← map_inv₀]; exact R.algebraMap_mem _⟩

theorem aux_lem_26126 : U R (2 : F) := by
  have := alg_hom_lem_80 (R := R) (2 : K); rwa [map_ofNat] at this

theorem aux_mem_lem_1754 : (4 : F) ∈ R := by
  have := R.algebraMap_mem (4 : K); rwa [map_ofNat] at this

theorem aux_mem_lem_957 {x y : F} (hx : x ∈ R) (hy : U R y) : x / y ∈ R := by
  rw [div_eq_mul_inv]; exact mul_mem hx hy.2

theorem aux_mem_lem_2753 {x : F} (hx : U R x) : x ∈ R := hx.1

theorem det_lem_55 (M : Matrix (Fin 3) (Fin 3) F) (h : ∀ i j, M i j ∈ R) : M.det ∈ R := by
  rw [Matrix.det_fin_three]
  apply_rules (maxDepth := 400) [sub_mem, add_mem, mul_mem]

variable (D : Derivation K F F) (δ : F → F) (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R)
include hD

theorem aux_lem_17738 {b : Fin 4 → F} (hb : ∀ i, b i ∈ R) (i j : Fin 4) : aux_sym_68 D b i j ∈ R :=
  sub_mem (mul_mem (hb i) (hD _ (hb j))) (mul_mem (hb j) (hD _ (hb i)))

include hδ

theorem aux_mem_lem_550 {b : Fin 4 → F} (hb : ∀ i, b i ∈ R) (k : Fin 4) : aux_sym_3 D δ b k ∈ R := by
  unfold aux_sym_3 aux_sym_14
  refine mul_mem aux_mem_lem_1754 (det_lem_55 _ fun i j => ?_)
  simp only [Matrix.of_apply]
  fin_cases j
  · simpa using hb _
  · simpa using hD _ (hb _)
  · simpa using hδ _ (hb _)

theorem aux_mem_lem_2627 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) (hbe : U R (aux_sym_246 b)) : aux_sym_2142 D δ b ∈ R := by
  unfold aux_sym_2142 lam symbol
  have hm : ∀ i, b i ∈ R := fun i => (hb i).1
  apply_rules (maxDepth := 400)
    [mul_mem, sub_mem, aux_mem_lem_957, aux_lem_17738, hD, hδ, aux_mem_lem_2753, aux_lem_11927, aux_lem_8715, aux_lem_13005, aux_lem_26126]

theorem aux_mem_lem_2693 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : aux_decl_519 D δ b ∈ R := by
  unfold aux_decl_519
  have hm : ∀ i, b i ∈ R := fun i => (hb i).1
  have hmi : ∀ k, aux_sym_3 D δ b k ∈ R := aux_mem_lem_550 D δ hD hδ hm
  have aux_sym_7039 : ∀ i j, aux_sym_68 D b i j ∈ R := aux_lem_17738 D hD hm
  apply_rules (maxDepth := 400) [hmi, aux_sym_7039, mul_mem, add_mem, pow_mem, aux_mem_lem_957, aux_lem_13005]

theorem aux_mem_lem_2580 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : auxDef_6083 D δ b ∈ R := by
  unfold auxDef_6083 aux_sym_246
  have hm : ∀ i, b i ∈ R := fun i => (hb i).1
  have hmi : ∀ k, aux_sym_3 D δ b k ∈ R := aux_mem_lem_550 D δ hD hδ hm
  have aux_sym_7039 : ∀ i j, aux_sym_68 D b i j ∈ R := aux_lem_17738 D hD hm
  apply_rules (maxDepth := 400) [hmi, aux_sym_7039, mul_mem, add_mem, sub_mem, pow_mem, aux_mem_lem_957, aux_lem_13005]

end alg


section val
variable {K F : Type} [Field K] [Field F] [Algebra K F] {R : Subalgebra K F}
  (D : Derivation K F F) (δ : F → F) (w : Valuation F Γ)
  (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hw : ∀ g ∈ R, 0 ≤ aux_sym_9748 (w g))

theorem aux_lem_10644 : U R (4 : F) := by
  have := alg_hom_lem_80 (R := R) (4 : K); rwa [map_ofNat] at this

include hw

theorem aux_eq_zero_lem_387 {g : F} (hg : U R g) : aux_sym_9748 (w g) = 0 := by
  have h1 := hw g hg.1
  have h2 := hw _ hg.2
  rw [map_inv₀, aux_eq_lem_4225] at h2
  omega

theorem aux_eq_zero_lem_1088 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : aux_sym_9748 (aux_sym_4 w b) = 0 :=
  of_finset_lem_138 _ _ fun i => aux_eq_zero_lem_387 w hw (hb i)

theorem aux_eq_zero_lem_757 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : aux_sym_9748 (aux_sym w b) = 0 :=
  aux_lem_32974 (aux_lem_22288 (aux_eq_zero_lem_387 w hw (hb 0)) (aux_eq_zero_lem_387 w hw (hb 1))) (aux_eq_zero_lem_1088 w hw hb)

theorem aux_eq_zero_lem_2158 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) (hbe : U R (aux_sym_246 b)) : aux_sym_9748 (aux_sym_5 w b) = 0 :=
  aux_lem_32974 (aux_eq_zero_lem_387 w hw hbe) (aux_lem_16052 (aux_eq_zero_lem_1088 w hw hb) 8)

include hD

theorem aux_le_lem_6881 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : 0 ≤ aux_sym_9748 (aux_sym_2 D w b) :=
  aux_le_lem_10291 (le_of_finset_lem_15 _ _ fun _ => hw _ (aux_lem_17738 D hD (fun i => (hb i).1) _ _)) (aux_lem_16052 (aux_eq_zero_lem_1088 w hw hb) 2)

theorem aux_le_lem_6704 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : 0 ≤ aux_sym_9748 (aux_sym_6 D w b) :=
  aux_le_lem_10291 (aux_le_lem_522 (hw _ (aux_lem_17738 D hD (fun i => (hb i).1) _ _))
    (hw _ (aux_lem_17738 D hD (fun i => (hb i).1) _ _))) (aux_lem_16052 (aux_eq_zero_lem_1088 w hw hb) 2)

theorem aux_le_lem_6439 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : 0 ≤ aux_sym_9748 (aux_sym_2030 D w b) :=
  aux_le_lem_10291 (hw _ (aux_lem_17738 D hD (fun i => (hb i).1) _ _)) (aux_lem_16052 (aux_eq_zero_lem_1088 w hw hb) 2)

include hδ

theorem aux_le_lem_10023 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) (k : Fin 4) : 0 ≤ aux_sym_9748 (aux_sym_6281 D w δ b k) :=
  aux_le_lem_10291 (hw _ (aux_mem_lem_550 D δ hD hδ (fun i => (hb i).1) k)) (aux_lem_16052 (aux_eq_zero_lem_1088 w hw hb) 3)

theorem aux_le_lem_5828 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : 0 ≤ aux_sym_9748 (aux_sym_9735 D w δ b) :=
  le_of_finset_lem_15 _ _ fun k => aux_le_lem_10023 D δ w hD hδ hw hb k

theorem aux_le_lem_6526 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) (hbe : U R (aux_sym_246 b)) :
    0 ≤ aux_sym_9748 (aux_sym_2658 D w δ b) := by
  unfold aux_sym_2658 aux_sym_7
  have hn := aux_le_lem_6704 D w hD hw hb
  have he := aux_le_lem_6881 D w hD hw hb
  have hm := aux_eq_zero_lem_757 w hw hb
  have hnb := aux_eq_zero_lem_2158 w hw hb hbe
  refine aux_le_lem_522 (aux_le_lem_522 (aux_sym_6155 (aux_lem_17651 hn he) 2) (aux_le_lem_10291 (aux_lem_17651 (aux_sym_6155 he 4) (aux_sym_6155 (aux_le_lem_8153 hnb) 2))
    (aux_lem_30670 (aux_lem_16052 hm 4) (aux_lem_22288 hnb (aux_lem_30670 (aux_eq_zero_lem_387 w hw aux_lem_10644) (aux_lem_16052 hm 8)))))) ?_
  split_ifs
  · exact aux_sym_6155 (hw _ (aux_mem_lem_2627 D δ hD hδ hb hbe)) 2
  · rw [aux_sym_8994]

theorem aux_le_lem_2040 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : 0 ≤ aux_sym_9748 (aux_sym_8363 D w δ b) := by
  unfold aux_sym_8363
  refine aux_lem_17651 (aux_le_lem_8153 (aux_eq_zero_lem_1088 w hw hb)) ?_
  have hb' : ∀ i, U R (![b 0, b 2, b 1, b 3] i) := by
    intro i; fin_cases i <;> simp <;> exact hb _
  split_ifs
  · exact hw _ (aux_mem_lem_2693 D δ hD hδ hb)
  · exact hw _ (aux_mem_lem_2580 D δ hD hδ hb)
  · exact hw _ (aux_mem_lem_2580 D δ hD hδ hb')

omit hD hδ hw in
theorem aux_lem_18905 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) (k i : Fin 4) : U R (aux_sym_634 k b i) := by
  fin_cases k <;> fin_cases i <;> simp [aux_sym_634, aux_sym_648] <;> exact hb _

theorem aux_le_lem_5103 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : 0 ≤ aux_sym_9748 (finsetDef_69 D w δ b) :=
  le_of_finset_lem_15 _ _ fun k => aux_le_lem_2040 D δ w hD hδ hw (aux_lem_18905 hb k)

theorem aux_le_lem_9084 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : 0 ≤ aux_sym_9748 (auxDef_5415 D w δ b) := by
  unfold auxDef_5415
  split_ifs
  · exact aux_lem_17651 (aux_le_lem_6704 D w hD hw hb) (aux_le_lem_6881 D w hD hw hb)
  · exact aux_le_lem_5103 D δ w hD hδ hw hb

end val

section aux_sym_10633
variable {K F : Type} [Field K] [Field F] [Algebra K F] {R : Subalgebra K F}

theorem aux_lem_6851 {a : Fin 4 → F} {ζ : F} (ha : ∀ i, U R (a i)) (hζ : U R ζ) (q : Fin 3 × Bool)
    (i : Fin 4) : U R (aux_sym_78 a ζ q i) := by
  rcases q with ⟨j, s⟩
  fin_cases j <;> cases s <;> fin_cases i <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648] <;>
    first | exact ha _ | exact aux_lem_11927 hζ (ha _)

theorem of_derivation_lem_140 (D : Derivation K F F) {a : Fin 4 → F} {ζ : F} (hA : ∀ g ∈ aux_sym_363 D a, U R g)
    (hζ : ζ ^ 8 = -1) (q : Fin 3 × Bool) : U R (aux_sym_246 (aux_sym_78 a ζ q)) := by
  rcases q with ⟨j, s⟩
  fin_cases j <;> cases s <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, aux_sym_246, mul_pow, hζ] <;>
    first | exact hA _ ⟨_, _, Or.inr (Or.inr (Or.inl rfl))⟩ | exact hA _ ⟨_, _, Or.inr (Or.inl rfl)⟩

end aux_sym_10633

end AuxNs1121

theorem AuxNs1121 : auxDef_11888 := by
  intro K F _ _ _ _ _ D S a z X hz _ d B hB h_step_31574
  obtain ⟨R, h_step_30675, hR⟩ := h_step_31574
  have hD : ∀ g ∈ R, D g ∈ R := fun g hg => (hR g hg).1
  have hδ : ∀ g ∈ R, S.δ d g ∈ R := fun g hg => (hR g hg).2.1
  have hw : ∀ g ∈ R, 0 ≤ aux_sym_9748 (S.w d g) := fun g hg => (hR g hg).2.2
  have hA : ∀ g ∈ aux_sym_363 D a, AuxNs1121.U R g := fun g hg => h_step_30675 g (hB hg)
  have ha : ∀ i, AuxNs1121.U R (a i) := fun i => hA _ ⟨i, i, Or.inl rfl⟩
  have hζ : AuxNs1121.U R (algebraMap K F z) := AuxNs1121.alg_hom_lem_80 z
  have h_step_18011 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hc := AuxNs1121.aux_lem_6851 ha hζ
  have hcb := AuxNs1121.of_derivation_lem_140 D hA h_step_18011
  refine ⟨?_, ?_, fun g hg => AuxNs1121.aux_eq_zero_lem_387 (S.w d) hw (hA g hg)⟩
  · unfold aux_sym_5675
    split_ifs with h1 h2
    · exact AuxNs1121.aux_le_lem_6526 D _ _ hD hδ hw (hc _) (hcb _)
    · exact AuxNs1121.aux_sym_6155 (AuxNs1121.aux_le_lem_522
        (AuxNs1121.aux_lem_17651 (AuxNs1121.aux_le_lem_6439 D _ hD hw (hc _))
          (AuxNs1121.aux_le_lem_6881 D _ hD hw ha))
        (AuxNs1121.aux_sym_6155 (AuxNs1121.aux_le_lem_10023 D _ _ hD hδ hw (hc _) 2) 2)) 2
    · exact AuxNs1121.aux_sym_6155 (AuxNs1121.aux_le_lem_522 (AuxNs1121.aux_le_lem_6881 D _ hD hw ha)
        (AuxNs1121.aux_le_lem_5828 D _ _ hD hδ hw ha)) 4
  · unfold aux_sym_261
    split_ifs with h1 h2
    · exact AuxNs1121.aux_le_lem_9084 D _ _ hD hδ hw (hc _)
    · exact AuxNs1121.aux_le_lem_5103 D _ _ hD hδ hw (hc _)
    · exact AuxNs1121.aux_le_lem_5103 D _ _ hD hδ hw ha

end aux_sym_5167.aux_sym_4461
