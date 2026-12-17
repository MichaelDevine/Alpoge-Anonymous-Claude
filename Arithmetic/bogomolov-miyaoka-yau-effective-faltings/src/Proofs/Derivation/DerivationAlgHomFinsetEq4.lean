import Proofs.Derivation.DerivationMatrixDet33

namespace aux_sym_5167.AuxNs6291.AuxNs253

open scoped Classical

namespace DerivationAlgHomNs8

variable {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]

theorem aux_sym_6589 (X : Frame k F) (f h : F) : aux_sym_31 X f h = f * X.D h := rfl

theorem aux_sym_8007 (P : aux_sym_9762 k F) (z : F) {i : ℤ} {f : F} (h : i < P.aux_sym_61 f) : P.aux_decl_4 z i f = 0 := by
  unfold aux_sym_9762.aux_decl_4; rw [if_pos h]

theorem eq_of_derivation_lem_525 (a : Derivation ℤ F F) {u : F} (hu : u ≠ 0) (n : ℤ) :
    a (u ^ n) = n * u ^ n * (a u / u) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [zpow_add_one₀ hu, a.leibniz, ih, smul_eq_mul, smul_eq_mul]
    push_cast
    field_simp
    ring
  | pred m ih =>
    rw [zpow_sub_one₀ hu, a.leibniz, ih, a.leibniz_inv, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    push_cast
    field_simp
    ring

theorem aux_lem_29471 (hC : AuxNs2638) (P : aux_sym_9762 k F) (n : ℤ) : P.aux_decl_218 0 (n : F) := by
  have := P.aux_sym_1816 hC.fld_124 (n : k)
  rwa [map_intCast] at this

end DerivationAlgHomNs8

open DerivationAlgHomNs8 in
theorem aux_lem_13579 : auxDef_2246 := by
  intro hC co la k F _ _ _ _ X d a ha
  have hM := hC.aux_sym_7194; have hA := hC.aux_sym_3120
  refine ⟨?_, fun P z hz => ?_⟩
  · let Z : F → Finset (aux_sym_9762 k F) := fun f => if hf : f = 0 then ∅ else (hC.fld_2726 k F f hf).toFinset
    have aux_sym_5944 : ∀ f P, P ∉ Z f → P.aux_decl_218 0 f := by
      intro f P hP
      by_cases hf : f = 0
      · exact Or.inl hf
      · right
        simp only [Z, dif_neg hf, Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_not] at hP
        omega
    let D := X.K.support ∪ Z X.x ∪ Z (a X.x)
    refine ⟨D, D.sup fun P => (1 - P.aux_sym_61 (a P.aux_sym_350)).toNat, fun P hP => ⟨P.aux_eq_lem_12895 hC.fld_1474, ?_⟩,
      fun P hP => ?_⟩
    · by_cases h0 : a P.aux_sym_350 = 0
      · exact Or.inl h0
      · right
        beta_reduce
        have : (1 - P.aux_sym_61 (a P.aux_sym_350)).toNat ≤ D.sup fun P => (1 - P.aux_sym_61 (a P.aux_sym_350)).toNat :=
          Finset.le_sup (f := fun P : aux_sym_9762 k F => (1 - P.aux_sym_61 (a P.aux_sym_350)).toNat) hP
        omega
    · simp only [D, Finset.mem_union, not_or] at hP
      obtain ⟨⟨hK0, hx⟩, hax⟩ := hP
      have hKP : X.K P = 0 := by simpa using hK0
      have hx0 := aux_sym_5944 _ _ hx
      have h_step_48477 := aux_sym_5944 _ _ hax
      obtain ⟨t, htd⟩ : ∃ t, t = X.x - algebraMap k F (P.val X.x) := ⟨_, rfl⟩
      have aux_sym_799 : P.aux_decl_218 1 t := htd ▸ P.aux_sym_1310 hC.aux_sym_7926 hx0
      have h_step_21322 : X.D t = 1 := by rw [htd, map_sub, X.hD, X.D.map_algebraMap, sub_zero]
      have aux_sym_9449 : t ≠ 0 := by intro h; rw [h, X.D.map_zero] at h_step_21322; exact zero_ne_one h_step_21322
      have hz := P.aux_eq_lem_12895 hC.fld_1474
      obtain ⟨c1, c2, aux_sym_10146, aux_sym_10046, aux_sym_4544, aux_sym_6327, aux_sym_6317, aux_sym_4986, aux_sym_9575, aux_sym_6475⟩ := co k F X P P.aux_sym_350 hz
      obtain ⟨hDz, h_step_47719⟩ := X.aux_ne_zero_lem_1183 hC.fld_124 hC.aux_sym_4124 hC.fld_949 hC.fld_1197 P hz
      have hm : P.aux_sym_61 t = 1 := by
        have aux_sym_1561 : P.aux_decl_218 (P.aux_sym_61 t - 1) (X.D t / X.D P.aux_sym_350) := by
          rw [aux_sym_4544]; intro l hl; rw [aux_sym_6327, aux_sym_8007 P _ (show l + 1 < P.aux_sym_61 t by omega), mul_zero]
        rw [h_step_21322, P.aux_iff_lem_967 (one_div_ne_zero hDz), one_div, P.aux_eq_lem_15486 hM hDz] at aux_sym_1561
        have := (P.aux_iff_lem_967 aux_sym_9449).mp aux_sym_799
        omega
      have hat : a t ∈ P.R := by
        rw [hC.aux_sym_1768 k F P]
        have : a t = a X.x - algebraMap k F (d (P.val X.x)) := by rw [htd, map_sub, ha]
        rw [this]; exact P.aux_sym_3675 hM hA h_step_48477 (P.aux_sym_1816 hC.fld_124 _)
      have hpres := ((hC.fld_264 k F P t a d hm ha).1).mpr hat
      rw [← hC.aux_sym_1768 k F P]
      exact hpres _ ((hC.aux_sym_1768 k F P _).mpr (Or.inr (by rw [hz]; norm_num)))
  obtain ⟨c1, c2, aux_sym_10146, aux_sym_10046, aux_sym_4544, aux_sym_6327, aux_sym_6317, aux_sym_4986, aux_sym_9575, aux_sym_6475⟩ := co k F X P z hz
  obtain ⟨hDz, hK⟩ := X.aux_ne_zero_lem_1183 hC.fld_124 hC.aux_sym_4124 hC.fld_949 hC.fld_1197 P hz
  have aux_sym_3490 := ((la k F X).2.2.2 d a ha).2
  have shift : ∀ N : ℕ, P.aux_decl_218 (1 - N) (a z) → ∀ i h, P.aux_decl_218 i h → P.aux_decl_218 (i - N) (a h) := by
    intro N hN i h hh
    rw [aux_sym_4544]; intro l hl
    rw [(hC.fld_264 k F P z a d hz ha).2 h l, (aux_sym_4544 i h).mp hh l (by omega), map_zero, zero_add]
    apply Finset.sum_eq_zero
    intro j hj
    by_cases hj' : j < 1 - N
    · rw [(aux_sym_4544 _ _).mp hN j hj', zero_mul, zero_mul]
    · rw [(aux_sym_4544 i h).mp hh (l - j + 1) (by omega), mul_zero]
  have h_step_31406 : ∀ n h, aux_decl_27 X n a h = X.D z ^ n * a (h / X.D z ^ n) + n * (X.D (a z) / X.D z) * h := by
    intro n h
    have e := aux_sym_3490 n z h hDz
    have hw : X.D z ^ n ≠ 0 := zpow_ne_zero _ hDz
    have h1 : aux_decl_27 X n a h = X.D z ^ n * (aux_decl_27 X n a h / X.D z ^ n) := by field_simp
    have e2 : X.D z ^ n * (h / X.D z ^ n) = h := by field_simp
    rw [h1, e, mul_add, mul_left_comm, e2]
  have h_step_23441 : ∀ n : ℤ, P.aux_decl_218 (-(n * X.K P)) (X.D z ^ n) := fun n =>
    Or.inr (le_of_eq (by rw [P.aux_eq_lem_11419 hM hDz, hK]; ring))
  refine ⟨fun N hN i h hh => ⟨shift N hN i h hh, fun n => ?_⟩, fun h0 h => ⟨fun hh => ?_, fun n hh => ?_⟩, ?_, ?_⟩
  · have h_step_24935 : P.aux_decl_218 (-N) (X.D (a z) / X.D z) := by
      rw [aux_sym_4544]; intro l hl; rw [aux_sym_6327, (aux_sym_4544 _ _).mp hN _ (by omega), mul_zero]
    have hg : P.aux_decl_218 (i + n * X.K P) (h / X.D z ^ n) := (aux_sym_9575 n (i + n * X.K P) h).mp (by simpa using hh)
    have t1 := P.aux_sym_1014 hM (h_step_23441 n) (shift N hN _ _ hg)
    have t2 := P.aux_sym_1014 hM (P.aux_sym_1014 hM (aux_lem_29471 hC P n) h_step_24935) hh
    rw [h_step_31406]
    exact hA k F P _ _ _ (P.aux_lem_27824 (by omega) t1) (P.aux_lem_27824 (by omega) t2)
  · have hp := ((hC.fld_264 k F P z a d hz ha).1).mpr ((hC.aux_sym_1768 k F P _).mpr h0)
    exact (hC.aux_sym_1768 k F P _).mp (hp h ((hC.aux_sym_1768 k F P _).mpr hh))
  · have hp := ((hC.fld_264 k F P z a d hz ha).1).mpr ((hC.aux_sym_1768 k F P _).mpr h0)
    have h_step_24935 : P.aux_decl_218 0 (X.D (a z) / X.D z) := by
      rw [aux_sym_4544]; intro l hl; rw [aux_sym_6327]
      by_cases h1 : l + 1 < 0
      · rw [(aux_sym_4544 _ _).mp h0 _ h1, mul_zero]
      · have : l + 1 = 0 := by omega
        rw [this]; simp
    have hg : P.aux_decl_218 0 (h / X.D z ^ n) := (aux_sym_9575 n 0 h).mp (by simpa using hh)
    have h_step_30175 : P.aux_decl_218 0 (a (h / X.D z ^ n)) := (hC.aux_sym_1768 k F P _).mp (hp _ ((hC.aux_sym_1768 k F P _).mpr hg))
    have := (aux_sym_9575 n 0 (aux_decl_27 X n a h)).mpr (by
      rw [aux_sym_3490 n z h hDz]
      exact hA k F P 0 _ _ h_step_30175 (by simpa using P.aux_sym_1014 hM (P.aux_sym_1014 hM (aux_lem_29471 hC P n) h_step_24935) hg))
    simpa using this
  · intro z' hz'
    obtain ⟨h_step_24666, hK'⟩ := X.aux_ne_zero_lem_1183 hC.fld_124 hC.aux_sym_4124 hC.fld_949 hC.fld_1197 P hz'
    let a' : Derivation ℤ F F := a - aux_sym_31 X (a z / X.D z)
    have hl' : ∀ c : k, a' (algebraMap k F c) = algebraMap k F (d c) := fun c => by
      simp only [a', Derivation.sub_apply, aux_sym_6589, X.D.map_algebraMap, mul_zero, sub_zero]; exact ha c
    have h_step_43236 : a' z = 0 := by simp only [a', Derivation.sub_apply, aux_sym_6589]; field_simp; ring
    have hp := ((hC.fld_264 k F P z a' d hz hl').1).mpr (by rw [h_step_43236]; exact P.R.zero_mem)
    have h1 : P.aux_decl_218 0 (a' z') := (hC.aux_sym_1768 k F P _).mp (hp _ ((hC.aux_sym_1768 k F P _).mpr (Or.inr (by rw [hz']; norm_num))))
    have h2 : P.aux_decl_218 (X.K P) (X.D z')⁻¹ := Or.inr (le_of_eq (by rw [P.aux_eq_lem_15486 hM h_step_24666, hK']))
    have e : a z' / X.D z' - a z / X.D z = a' z' * (X.D z')⁻¹ := by
      simp only [a', Derivation.sub_apply, aux_sym_6589]; field_simp
    rw [e]; simpa using P.aux_sym_1014 hM h1 h2
  · intro n j l
    have z0 : z ≠ 0 := by rintro rfl; rw [P.aux_sym_210] at hz; exact absurd hz (by norm_num)
    have hw : X.D z ^ n ≠ 0 := zpow_ne_zero _ hDz
    have e1 : aux_decl_27 X n a (z ^ l * X.D z ^ n) / X.D z ^ n =
        (l : k) • (z ^ (l - 1) * a z) + (n : k) • (z ^ l * (X.D (a z) / X.D z)) := by
      rw [aux_sym_3490 n z _ hDz, mul_div_cancel_right₀ _ hw, eq_of_derivation_lem_525 a z0 l, zpow_sub_one₀ z0]
      simp only [Algebra.smul_def, map_intCast]
      field_simp
    unfold aux_decl_138
    rw [e1, c1, c2, c2, aux_sym_10146, aux_sym_10146, aux_sym_6327]
    have e2 : j - (l - 1) = j - l + 1 := by ring
    rw [e2]
    push_cast
    ring
