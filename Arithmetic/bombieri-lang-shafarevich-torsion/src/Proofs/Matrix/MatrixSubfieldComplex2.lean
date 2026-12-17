module
public import Proofs.Matrix.MatrixComplexNormLe3
public import Proofs.Polynomial.PolyMatrixDet20

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs110

open Matrix Complex

variable {g M : ℕ}

def AuxNs3100 (M d H E : ℕ) (F : aux_sym_765 g) : Prop :=
  AuxNs3064 ⊤ M F ∧ AuxNs6355 d F ∧ ∀ m : auxDef_8359 g → ℤ, ∃ w : Fin (8 * M ^ 2) → ℤ,
    measureIntegralLinearMapDef M d m F = ∑ j, (w j : ℂ) * auxDef_11426 M ^ (j : ℕ) ∧
      ∑ j, |w j| ≤ H * ((aux_sym_5547 m).toNat + 1) ^ E

private theorem aux_eq_lem_3388 (hM : 0 < M) : auxDef_11426 M ^ (8 * M ^ 2) = 1 := by
  rw [auxDef_11426, ← Complex.exp_nat_mul]
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have h : ((8 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) = 2 * Real.pi * I := by
    push_cast
    field_simp
  rw [h, Complex.exp_two_pi_mul_I]

private theorem complex_sum_le_of_finset_lem_2 (hM : 0 < M) {ι : Type*} (s : Finset ι) (c : ι → ℤ) (n : ι → ℕ) :
    ∃ w : Fin (8 * M ^ 2) → ℤ, ∑ i ∈ s, (c i : ℂ) * auxDef_11426 M ^ n i = ∑ j, (w j : ℂ) * auxDef_11426 M ^ (j : ℕ) ∧
      ∑ j, |w j| ≤ ∑ i ∈ s, |c i| := by
  classical
  have hN : 0 < 8 * M ^ 2 := by positivity
  let f : ι → Fin (8 * M ^ 2) := fun i => ⟨n i % (8 * M ^ 2), Nat.mod_lt _ hN⟩
  have aux_sym_5406 : ∀ i, auxDef_11426 M ^ n i = auxDef_11426 M ^ (f i : ℕ) := fun i => by
    conv_lhs => rw [← Nat.div_add_mod (n i) (8 * M ^ 2)]
    rw [pow_add, pow_mul, aux_eq_lem_3388 hM, one_pow, one_mul]
  refine ⟨fun j => ∑ i ∈ s with f i = j, c i, ?_, ?_⟩
  · calc ∑ i ∈ s, (c i : ℂ) * auxDef_11426 M ^ n i = ∑ i ∈ s, (c i : ℂ) * auxDef_11426 M ^ (f i : ℕ) :=
          Finset.sum_congr rfl fun i _ => by rw [aux_sym_5406]
      _ = ∑ j, ∑ i ∈ s with f i = j, (c i : ℂ) * auxDef_11426 M ^ (f i : ℕ) := (Finset.sum_fiberwise s f _).symm
      _ = _ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          push_cast
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [(Finset.mem_filter.mp hi).2]
  · calc ∑ j, |∑ i ∈ s with f i = j, c i| ≤ ∑ j, ∑ i ∈ s with f i = j, |c i| :=
          Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ s, |c i| := Finset.sum_fiberwise s f _

private theorem aux_eq_lem_5092 (m m₁ : auxDef_8359 g → ℤ) :
    aux_sym_5547 (m - m₁) = aux_sym_5547 m - aux_sym_5547 m₁ := by
  simp only [aux_sym_5547, Pi.sub_apply, Finset.sum_sub_distrib]

private theorem aux_eq_zero_lem_73 (hM : 0 < M) (d₀ : ℕ) {F : aux_sym_765 g}
    (hF : ∀ x : aux_sym_1936 g, F.1 x = x.1 none ^ d₀) (m : auxDef_8359 g → ℤ) :
    measureIntegralLinearMapDef M d₀ m F = if m = 0 then 1 else 0 := by
  have hadm : AuxNs2141 (0 : auxDef_8359 g → ℤ) := fun p => by simp
  rw [sum_eq_of_complex_norm_lem hM (I := Unit) (d := fun _ => d₀) (m := fun _ => 0) (a := fun _ => 1)
    (fun _ => hadm) (fun _ _ => Set.toFinite _) (fun x => ⟨?_, (hasSum_fintype _).summable⟩) d₀ m]
  · simp [eq_comm]
  · rw [hF x]
    convert hasSum_fintype (fun _ : Unit => (1 : ℂ) * complexDef_264 M d₀ (0 : auxDef_8359 g → ℤ) x.1) using 1
    simp [complexDef_264]

theorem aux_le_lem_710 {m : auxDef_8359 g → ℤ} (hm : AuxNs2141 m) {T : ℤ}
    (hT : aux_sym_5547 m ≤ T) (p : auxDef_8359 g) : |m p| ≤ T := by
  have hdiag : ∀ j, 0 ≤ m (auxDef_12882 j) := fun j => by
    have h1 : 2 * |m (auxDef_12882 j)| ≤ m (auxDef_12882 j) + m (auxDef_12882 j) := hm (auxDef_12882 j)
    have h2 := abs_nonneg (m (auxDef_12882 j))
    linarith
  have hle : ∀ j, m (auxDef_12882 j) ≤ T := fun j =>
    (Finset.single_le_sum (fun i _ => hdiag i) (Finset.mem_univ j)).trans hT
  have h1 := hm p
  have h2 := hle p.1.1
  have h3 := hle p.1.2
  linarith

theorem AuxNs3100.mono {d H H' E E' : ℕ} {F : aux_sym_765 g} (hF : AuxNs3100 M d H E F) (hH : H ≤ H') (hE : E ≤ E') :
    AuxNs3100 M d H' E' F := by
  refine ⟨hF.1, hF.2.1, fun m => ?_⟩
  obtain ⟨w, hw, hb⟩ := hF.2.2 m
  refine ⟨w, hw, hb.trans ?_⟩
  have h1 : (1 : ℤ) ≤ ((aux_sym_5547 m).toNat : ℤ) + 1 := by omega
  exact mul_le_mul (by exact_mod_cast hH) (pow_le_pow_right₀ h1 hE) (by positivity) (by positivity)

private theorem AuxNs3100.aux_lem_439 {d d' H H' E E' : ℕ} {F : aux_sym_765 g} (hF : AuxNs3100 M d H E F) (hd : d = d')
    (hH : H = H') (hE : E = E') : AuxNs3100 M d' H' E' F := by
  subst hd hH hE
  exact hF

private theorem aux_lem_32762 {d H E : ℕ} : AuxNs3100 M d H E (0 : aux_sym_765 g) := by
  refine ⟨?_, aux_lem_19906 d, fun m => ⟨0, by simp, by simp⟩⟩
  simpa using alg_hom_complex_of_subfield_lem (g := g) (L := ⊤) M (Subfield.zero_mem ⊤)

theorem aux_lem_10132 (hM : 0 < M) : AuxNs3100 M 0 1 0 (1 : aux_sym_765 g) := by
  refine ⟨?_, ?_, fun m => ?_⟩
  · simpa using alg_hom_complex_of_subfield_lem (g := g) (L := ⊤) M (Subfield.one_mem ⊤)
  · simpa using alg_hom_complex_lem_23 (g := g) 1
  · obtain ⟨w, hw, hb⟩ := complex_sum_le_of_finset_lem_2 hM (Finset.univ : Finset Unit)
      (fun _ => if m = 0 then 1 else 0) (fun _ => 0)
    refine ⟨w, ?_, hb.trans ?_⟩
    · rw [← hw, aux_eq_zero_lem_73 hM 0 (fun x => by rw [pow_zero]; rfl) m]
      split_ifs <;> simp
    · split_ifs <;> simp

theorem aux_lem_18897 (hM : 0 < M) : AuxNs3100 M 1 1 0 (auxDef_13853 g) := by
  refine ⟨of_subfield_complex_lem_12 ⊤ M, aux_lem_24733, fun m => ?_⟩
  obtain ⟨w, hw, hb⟩ := complex_sum_le_of_finset_lem_2 hM (Finset.univ : Finset Unit)
    (fun _ => if m = 0 then 1 else 0) (fun _ => 0)
  refine ⟨w, ?_, hb.trans ?_⟩
  · rw [← hw, aux_eq_zero_lem_73 hM 1 (fun x => by rw [pow_one]; rfl) m]
    split_ifs <;> simp
  · split_ifs <;> simp

theorem AuxNs3100.add {d H H' E : ℕ} {F G : aux_sym_765 g} (hF : AuxNs3100 M d H E F) (hG : AuxNs3100 M d H' E G) :
    AuxNs3100 M d (H + H') E (F + G) := by
  refine ⟨hF.1.add hG.1, hF.2.1.add hG.2.1, fun m => ?_⟩
  obtain ⟨w, hw, hb⟩ := hF.2.2 m
  obtain ⟨w', hw', hb'⟩ := hG.2.2 m
  refine ⟨w + w', ?_, ?_⟩
  · rw [map_add, hw, hw', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.add_apply, Int.cast_add]
    ring
  · calc ∑ j, |(w + w') j| ≤ ∑ j, |w j| + ∑ j, |w' j| := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun j _ => abs_add_le _ _
      _ ≤ _ := by
          push_cast
          linarith

theorem AuxNs3100.aux_sym_128 {d H E : ℕ} {F : aux_sym_765 g} (hF : AuxNs3100 M d H E F) (a : ℤ) :
    AuxNs3100 M d (a.natAbs * H) E ((a : ℂ) • F) := by
  refine ⟨hF.1.smul (Subfield.mem_top _), hF.2.1.smul _, fun m => ?_⟩
  obtain ⟨w, hw, hb⟩ := hF.2.2 m
  refine ⟨fun j => a * w j, ?_, ?_⟩
  · rw [map_smul, hw, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  · simp_rw [abs_mul]
    rw [← Finset.mul_sum]
    push_cast
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hb (abs_nonneg a)

theorem AuxNs3100.aux_lem_27949 (hM : 0 < M) {d H E : ℕ} {F : aux_sym_765 g} (hF : AuxNs3100 M d H E F)
    (e : ℕ) : AuxNs3100 M d H E (auxDef_11426 M ^ e • F) := by
  refine ⟨hF.1.smul (Subfield.mem_top _), hF.2.1.smul _, fun m => ?_⟩
  obtain ⟨w, hw, hb⟩ := hF.2.2 m
  obtain ⟨w', hw', hb'⟩ := complex_sum_le_of_finset_lem_2 hM Finset.univ w (fun j => (j : ℕ) + e)
  refine ⟨w', ?_, hb'.trans hb⟩
  rw [map_smul, hw, smul_eq_mul, Finset.mul_sum, ← hw']
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_add]
  ring

theorem sum_mem_of_finset_lem_4 {ι : Type*} (s : Finset ι) {d E : ℕ} (H : ι → ℕ) (F : ι → aux_sym_765 g)
    (hF : ∀ i ∈ s, AuxNs3100 M d (H i) E (F i)) : AuxNs3100 M d (∑ i ∈ s, H i) E (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact aux_lem_32762
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

theorem AuxNs3100.mul (hM : 0 < M) {d d' H H' E E' : ℕ} {F G : aux_sym_765 g} (hF : AuxNs3100 M d H E F)
    (hG : AuxNs3100 M d' H' E' G) :
    AuxNs3100 M (d + d') (2 ^ Fintype.card (auxDef_8359 g) * H * H') (E + E' + Fintype.card (auxDef_8359 g))
      (F * G) := by
  classical
  refine ⟨hF.1.mul hG.1, hF.2.1.mul hG.2.1, fun m => ?_⟩
  choose w₁ hw₁ hb₁ using hF.2.2
  choose w₂ hw₂ hb₂ using hG.2.2
  set t := (aux_sym_5547 m).toNat with ht
  have htm : aux_sym_5547 m ≤ t := Int.self_le_toNat _
  set s := (Fintype.piFinset fun _ : auxDef_8359 g => Finset.Icc (-(t : ℤ)) t).filter
    (fun m₁ => AuxNs2141 m₁ ∧ AuxNs2141 (m - m₁)) with hs
  have aux_sym_6778 : ∀ m₁, AuxNs2141 m₁ → AuxNs2141 (m - m₁) →
      aux_sym_5547 m₁ ≤ t ∧ aux_sym_5547 (m - m₁) ≤ t := by
    intro m₁ h1 h2
    have e1 := aux_le_lem_2018 h1
    have e2 := aux_le_lem_2018 h2
    have aux_sym_7858 := aux_eq_lem_5092 m m₁
    constructor <;> linarith
  have hsub : ∀ m₁, AuxNs2141 m₁ → AuxNs2141 (m - m₁) → m₁ ∈ s := by
    intro m₁ h1 h2
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun p => Finset.mem_Icc.mpr
      (abs_le.mp (aux_le_lem_710 h1 (aux_sym_6778 m₁ h1 h2).1 p)), h1, h2⟩
  obtain ⟨w, hw, hb⟩ := complex_sum_le_of_finset_lem_2 hM (s ×ˢ (Finset.univ ×ˢ Finset.univ))
    (fun x => w₁ x.1 x.2.1 * w₂ (m - x.1) x.2.2) (fun x => (x.2.1 : ℕ) + (x.2.2 : ℕ))
  refine ⟨w, ?_, hb.trans ?_⟩
  · rw [sum_eq_of_finset_lem_33 hM hF.1 hG.1 hF.2.1 hG.2.1 m s hsub, ← hw, Finset.sum_product]
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    rw [Finset.sum_product, hw₁, hw₂, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    dsimp only
    push_cast
    ring
  · have hcard : (s.card : ℤ) ≤ (2 * (t : ℤ) + 1) ^ Fintype.card (auxDef_8359 g) := by
      have h := Finset.card_filter_le (Fintype.piFinset fun _ : auxDef_8359 g => Finset.Icc (-(t : ℤ)) t)
        (fun m₁ => AuxNs2141 m₁ ∧ AuxNs2141 (m - m₁))
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc] at h
      have h2 : ((t : ℤ) + 1 - -(t : ℤ)).toNat = 2 * t + 1 := by omega
      rw [h2] at h
      exact_mod_cast h
    calc ∑ x ∈ s ×ˢ (Finset.univ ×ˢ Finset.univ), |w₁ x.1 x.2.1 * w₂ (m - x.1) x.2.2|
        = ∑ m₁ ∈ s, (∑ j, |w₁ m₁ j|) * ∑ k, |w₂ (m - m₁) k| := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun m₁ _ => ?_
          rw [Finset.sum_product, Finset.sum_mul_sum]
          simp only [abs_mul]
      _ ≤ ∑ m₁ ∈ s, ((H : ℤ) * ((t : ℤ) + 1) ^ E) * ((H' : ℤ) * ((t : ℤ) + 1) ^ E') := by
          refine Finset.sum_le_sum fun m₁ hm₁ => ?_
          obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hm₁
          obtain ⟨aux_sym_5336, aux_sym_5555⟩ := aux_sym_6778 m₁ h1 h2
          have e1 : (((aux_sym_5547 m₁).toNat : ℤ) + 1) ^ E ≤ ((t : ℤ) + 1) ^ E :=
            pow_le_pow_left₀ (by positivity) (by omega) E
          have e2 : (((aux_sym_5547 (m - m₁)).toNat : ℤ) + 1) ^ E' ≤ ((t : ℤ) + 1) ^ E' :=
            pow_le_pow_left₀ (by positivity) (by omega) E'
          refine mul_le_mul ((hb₁ m₁).trans ?_) ((hb₂ _).trans ?_) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
            (by positivity)
          · exact mul_le_mul_of_nonneg_left e1 (by positivity)
          · exact mul_le_mul_of_nonneg_left e2 (by positivity)
      _ = (s.card : ℤ) * (((H : ℤ) * ((t : ℤ) + 1) ^ E) * ((H' : ℤ) * ((t : ℤ) + 1) ^ E')) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (t : ℤ) + 1) ^ Fintype.card (auxDef_8359 g) *
            (((H : ℤ) * ((t : ℤ) + 1) ^ E) * ((H' : ℤ) * ((t : ℤ) + 1) ^ E')) := by
          gcongr
      _ ≤ (2 * ((t : ℤ) + 1)) ^ Fintype.card (auxDef_8359 g) *
            (((H : ℤ) * ((t : ℤ) + 1) ^ E) * ((H' : ℤ) * ((t : ℤ) + 1) ^ E')) := by
          gcongr
          omega
      _ = _ := by
          rw [mul_pow]
          push_cast
          ring

theorem card_sum_mem_of_finset_lem_10 (hM : 0 < M) {ι : Type*} (s : Finset ι) (d H E : ι → ℕ) (F : ι → aux_sym_765 g)
    (hF : ∀ i ∈ s, AuxNs3100 M (d i) (H i) (E i) (F i)) :
    AuxNs3100 M (∑ i ∈ s, d i) (∏ i ∈ s, 2 ^ Fintype.card (auxDef_8359 g) * H i)
      (∑ i ∈ s, (E i + Fintype.card (auxDef_8359 g))) (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty]
    exact aux_lem_10132 hM
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, Finset.prod_insert ha]
    exact ((hF a (Finset.mem_insert_self a s)).mul hM (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))).mono
      le_rfl (by omega)

theorem AuxNs3100.pow (hM : 0 < M) {d H E : ℕ} {F : aux_sym_765 g} (hF : AuxNs3100 M d H E F) (k : ℕ) :
    AuxNs3100 M (d * k) ((2 ^ Fintype.card (auxDef_8359 g) * H) ^ k) ((E + Fintype.card (auxDef_8359 g)) * k)
      (F ^ k) := by
  induction k with
  | zero => simpa using aux_lem_10132 (g := g) hM
  | succ k ih =>
    rw [pow_succ]
    exact (ih.mul hM hF).aux_lem_439 (by ring) (by ring) (by ring)

end aux_sym_5167.aux_sym_6953.AuxNs110
