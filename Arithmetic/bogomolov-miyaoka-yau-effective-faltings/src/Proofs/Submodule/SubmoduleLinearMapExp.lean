import Proofs.General.Nnreal15

noncomputable section

namespace aux_sym_5167.AuxNs6225.Loc.AuxNs2861

open Module AuxNs6291 Val
open scoped NNReal Classical

set_option linter.unusedVariables false in
def linearMapFinsetSumDef_3 (g n₀ n₁ : ℕ) (A : ℝ) : Prop :=
  valuationNnrealDef_4 fun L Ω F _ _ _ _ _ X β s b => aux_sym_2928 Ω F = g → ∀ (r ν : ℕ) (m : ℕ → ℕ) (u : Fin r → Fin s → Ω)
    (ξ : Fin r → F →ₗ[Ω] Ω) (G : ∀ w, Fin (dim g w) → F) (q : Ω) (α δ θ : ℝ), ν ≤ dim g 2 → (∀ i, 0 < m i) →
    0 ≤ α → α ≤ 1 → 0 ≤ δ → 0 ≤ θ → (∀ a, ∀ η ∈ X.R 2 0, ξ a η = aux_sym_352 X b (u a) η) →
    AuxNs306 (fun a => β a) X b n₀ n₁ G q ν u δ θ → AuxNs5263 (fun a => β a) X n₀ n₁ G q ν m δ →
      linearMapFinsetSumDef_2 L X β ξ ((2 * g - 2) * (max θ (aux_sym_308 (fun a => β a) b u 1 - α * aux_sym_358 (fun a => β a) q) +
        aux_sym_308 (fun a => β a) b u r - aux_sym_308 (fun a => β a) b u 1) +
          3 * (α ^ 2 * ∑ i ∈ Finset.range ν, (1 / m i : ℝ)) * aux_sym_358 (fun a => β a) q + A * δ)

theorem aux_sym_4185 (T : AuxNs210) (aux_sym_2765 : valuationMatrixDetDef) (hb : AuxNs4600) (hm : auxDef_5085) (hs : AuxNs1833) (hS : Span) (hu : auxDef_2690)
    (h2 : auxDef_9735) (h4 : AuxStruct286) (h5 : auxDef_110) (hd : linearMapExpFinsetDef_2) (g : ℕ) :
    linearMapFinsetSumDef_3 g 7 17 ((2 * g - 2) * (4 * dim g 2 + 5 : ℕ)) := by
  intro L Ω F _ _ _ _ _ _ t₀ hB X β hg s b h_step_42392 rfl r ν m u ξ G q α δ θ hν hm' a0 a1 hδ hθ hξ hc ht ε hε
  obtain ⟨χ, hχ⟩ : ∃ χ : ℝ, χ = 2 * aux_sym_2928 Ω F - 2 := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = 4 * dim (aux_sym_2928 Ω F) 2 + 5 := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = aux_sym_358 (aux_decl_53 β.1) q := ⟨_, rfl⟩
  have g2 : 0 < χ := by
    have : (2 : ℝ) ≤ aux_sym_2928 Ω F := by exact_mod_cast hg
    linarith
  have mid : ∀ x y : ℝ, x < y → ∃ c : Ω, β.1 c ≠ 0 ∧ x < aux_sym_6360 (β.1 c) ∧ aux_sym_6360 (β.1 c) < y := fun x y h => by
    obtain ⟨c, c0, c1, c2⟩ := aux_sym_3292.aux_lem_375 hB β (s := ⟨Real.exp (-y), (Real.exp_pos _).le⟩)
      (s' := ⟨Real.exp (-x), (Real.exp_pos _).le⟩) (Real.exp_lt_exp.mpr (by linarith))
    have aux_sym_10146 : (0 : ℝ) < β.1 c := (Real.exp_pos _).trans c1
    exact ⟨c, (map_ne_zero _).mpr c0, lt_neg.mp ((Real.log_lt_iff_lt_exp aux_sym_10146).mpr c2),
      neg_lt.mp ((Real.lt_log_iff_exp_lt aux_sym_10146).mpr c1)⟩
  have lt : ∀ {x y : ℝ≥0}, x ≠ 0 → y ≠ 0 → aux_sym_6360 x < aux_sym_6360 y → y < x := fun hx hy h =>
    lt_of_not_ge fun h' => h.not_ge ((iff_of_nnreal_lem_7 hy hx).mpr h')
  obtain ⟨η, hη, e1⟩ : ∃ η > 0, ε = χ * (n + 3) * η := ⟨ε / (χ * (n + 3)), by positivity, by field_simp⟩
  obtain ⟨κ, aux_sym_5270, aux_sym_5336, aux_sym_5555⟩ := mid δ (δ + η) (by linarith)
  have aux_sym_3657 : β.1 κ ≤ 1 := ((iff_of_nnreal_lem_11 aux_sym_5270).mp (hδ.trans_lt aux_sym_5336)).le
  have aux_sym_9236 : β.1 κ * Real.exp δ ≤ 1 :=
    ((exp_iff_lem_9 aux_sym_5270 ⟨_, (Real.exp_pos δ).le⟩ 0).mp (Real.exp_le_exp.mpr (by linarith))).trans_eq Real.exp_zero
  have sc := fun w (hw : w ∈ ({2, 7, 17, 30, 32} : Finset ℕ)) => h4 L Ω F t₀ hB X β hg s b h_step_42392 w _ (G w) δ κ
    (by simp at hw; omega) aux_sym_9236 (hc.aux_sym_3679 w hw)
  obtain ⟨S, M, E, μ, hM, hE, hμ⟩ := hs L Ω F t₀ hB X β hg η hη
  have aux_sym_3452 := hb L Ω F t₀ hB X β S M hM.pre
  have m0 : β.1 μ ≠ 0 := (map_ne_zero _).mpr hE.small.1
  have m1 := (iff_of_nnreal_lem_11 m0).mpr hE.small.2
  have aux_sym_3129 : β.1 κ ^ n * β.1 μ ^ 2 ≠ 0 := by simp only [ne_eq, mul_eq_zero, pow_eq_zero_iff', aux_sym_5270, m0]; simp
  obtain ⟨y, hy⟩ : ∃ y, y = aux_sym_6360 (β.1 κ ^ n * β.1 μ ^ 2) := ⟨_, rfl⟩
  have aux_sym_2778 : y = n * aux_sym_6360 (β.1 κ) + 2 * aux_sym_6360 (β.1 μ) := by
    rw [hy, aux_lem_10854 (pow_ne_zero _ aux_sym_5270) (pow_ne_zero _ m0), aux_lem_27474, aux_lem_27474]
    rfl
  have y2 : 0 ≤ y := aux_sym_2778 ▸ add_nonneg (mul_nonneg n.cast_nonneg (hδ.trans aux_sym_5336.le)) (by linarith)
  have pl := aux_le_lem_1871 T h2 L Ω F t₀ hB X β hg s b h_step_42392 r u
  have x1 := le_max_left θ (aux_sym_308 (aux_decl_53 β.1) b u 1 - α * τ)
  have aux_sym_9368 := le_max_right θ (aux_sym_308 (aux_decl_53 β.1) b u 1 - α * τ)
  have aux_sym_9616 : α * y ≤ y := mul_le_of_le_one_left y2 a1
  obtain ⟨P, w, p1, p2, aux_sym_838, aux_sym_2364⟩ : ∃ (P : Finset S.aux_sym_10325) (w : Ω), P ⊆ E ∧ (∀ γ ∈ P, M.aux_sym_7899 β.1 γ w) ∧
      (∀ φ ∈ algHomFinsetDef X β.1 M P w, ∀ a, β.1 (ξ a φ) ≤ Real.exp (max θ (aux_sym_308 (aux_decl_53 β.1) b u 1 - α * τ) + η + y)) ∧
      ∑ γ ∈ P, aux_sym_6360 (β.1 w) ^ 2 / M.aux_sym_272 γ ≤ (α ^ 2 * ∑ i ∈ Finset.range ν, (1 / m i : ℝ)) * τ := by
    rcases le_or_gt (α * (τ - y)) 0 with h | h
    · exact ⟨∅, 1, by simp, by simp, fun φ hφ a => hξ a φ hφ.1 ▸ (pl φ ⟨hφ.1, hφ.2.1⟩ a).trans
        (Real.exp_le_exp.mpr (by linarith)), mul_nonneg (by positivity) (hτ ▸ le_max_left _ _)⟩
    have t1 : 0 < τ - y := (pos_iff_pos_of_mul_pos h).mp (a0.lt_of_ne fun e => by simp [← e] at h)
    have q0 : β.1 q ≠ 0 := (map_ne_zero _).mpr hc.ne
    have t2 : τ = aux_sym_6360 (β.1 q) := hτ.trans (max_eq_right_of_lt
      ((lt_max_iff.mp ((show 0 < τ by linarith).trans_eq hτ)).resolve_left (lt_irrefl _)))
    obtain ⟨l, c, g, hl⟩ := hm L Ω F t₀ hB hg X β S M hM hE.aux_sym_1380 E hE.aux_sym_8482
    have c0 : ∀ γ ∈ E, β.1 (c γ) ≠ 0 := fun γ h => (map_ne_zero _).mpr (hl.size γ h).1
    have c2 : ∀ γ ∈ E, M.aux_sym_272 γ = aux_sym_6360 (β.1 (c γ)) := fun γ h => congrArg aux_sym_6360 (hl.size γ h).2.symm
    obtain ⟨ρ, hρ⟩ := linear_map_sum_eq_of_valuation_lem T h_step_42392 (hc.aux_sym_3679 32 (by simp))
    have hν' : ν ≤ dim (aux_sym_2928 Ω F) 32 := hν.trans (Nat.mul_le_mul_right _ (by norm_num))
    have co : ∀ (t : ℕ → ℝ≥0) φ, AuxNs985 (aux_decl_53 β.1) (G 32) ν (fun j => Real.exp δ * t j) φ → ∀ i : Fin ν,
        β.1 (κ * ρ φ (i.castLE hν')) ≤ t i := by
      rintro t _ ⟨c, rfl, hc⟩ i
      rw [hρ, map_mul, ← NNReal.coe_le_coe, NNReal.coe_mul]
      exact (mul_le_mul_of_nonneg_left (hc _ i.2) (NNReal.coe_nonneg _)).trans
        (mul_assoc (β.1 κ : ℝ) _ _ ▸ mul_le_of_le_one_left (NNReal.coe_nonneg _) aux_sym_9236)
    have sp := hS L Ω F t₀ hB hg X β S M hM E μ hE
    obtain ⟨σ, σ1, σ2, σ3⟩ := le_of_linear_map_finset_lem_2 aux_sym_2765 hl (aux_sym_3452 32).2.2.1 ((aux_sym_3452 2).2.2.2 30)
      (fun γ h => (iff_of_nnreal_lem_11 (c0 γ h)).mp (c2 γ h ▸ m1.trans (hE.len γ h).2)) G q κ μ m
      (fun i => .proj (i.castLE hν') ∘ₗ ρ) (Fin.castLE hν') hν aux_sym_3657 hE.small.2.le hm'
      (hn ▸ lt aux_sym_3129 q0 (by linarith)) sc
      (fun i j => by simpa [Pi.single_apply, eq_comm] using congrFun (hρ (Pi.single j 1)) (i.castLE hν'))
      (Fin.castLE_injective _) (fun i j j' k => co (fun j => β.1 q ^ m j) _ (ht.wr j j' k) i)
      (fun i j k hj => co (fun _ => β.1 q) _ (ht.sq j k hj) i) sp
    obtain ⟨w, aux_sym_6643, aux_sym_3055, aux_sym_2416⟩ := mid _ _ (max_lt h (sub_lt_self _ hη))
    rw [max_lt_iff] at aux_sym_3055
    have aux_sym_9490 := (iff_of_nnreal_lem_11 aux_sym_6643).mp aux_sym_3055.1
    have n1 : ∀ i : Fin ν, (1 : ℝ) ≤ m i := fun i => Nat.one_le_cast.mpr (hm' i)
    have aux_sym_6544 : ∀ i : Fin ν, m i * (τ - y) ≤ M.aux_sym_272 (σ i) := fun i => by
      have := (iff_of_nnreal_lem_7 (pow_ne_zero _ q0) (mul_ne_zero aux_sym_3129 (c0 _ (σ2 i).1))).mpr (hn ▸ (σ2 i).2)
      rw [aux_lem_10854 aux_sym_3129 (c0 _ (σ2 i).1), aux_lem_27474, ← t2, ← hy, ← c2 _ (σ2 i).1] at this
      nlinarith [n1 i]
    have sub : Finset.univ.image σ ⊆ E := Finset.image_subset_iff.mpr fun i _ => (σ2 i).1
    refine ⟨_, w, sub, Finset.forall_mem_image.mpr fun i _ => ⟨aux_sym_9490, fun _ => ?_⟩, fun φ hφ a => ?_, ?_⟩
    · refine (hl.size _ (σ2 i).1).2 ▸ lt aux_sym_6643 (c0 _ (σ2 i).1) ?_
      nlinarith [n1 i, aux_sym_6544 i, c2 _ (σ2 i).1]
    · choose! e e1 e2 using hφ.2.2
      obtain ⟨f1, f2⟩ := hl.split le_rfl (aux_sym_3452 2).2.2.1 sub e (fun γ h => (e1 γ h).trans aux_sym_9490.le) ⟨hφ.1, hφ.2.1⟩
      obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = φ - ∑ γ ∈ Finset.univ.image σ, e γ • g 2 γ := ⟨_, rfl⟩
      rw [← hψ] at f1 f2
      have aux_sym_5284 := AuxNs1395.aux_sym_32 aux_sym_3657 (2 * dim (aux_sym_2928 Ω F) 2)
      have aux_sym_2616 := (aux_sym_3452 2).2.2.1 (aux_sym_9718 aux_sym_5284 (aux_mem_lem_519 f1))
      have s2 := (sc 2 (by simp)).1
      have aux_sym_9003 := hc.op _ (h5 Ω F X β.1 _ ν G q 0 κ (μ ^ 2) _ aux_sym_3657 (AuxNs1395.aux_sym_32 hE.small.2.le 2) (by simp) sc
        ((aux_sym_3452 2).2.2.2 30) aux_sym_2616 fun z hz => by
        obtain ⟨f, u1, aux_sym_8753, aux_sym_10939⟩ := hu L Ω F t₀ hB hg X β S M hM hE.aux_sym_1380 E hE.aux_sym_8482
          (.range fun j : Fin (dim (aux_sym_2928 Ω F) 2) => (if ν ≤ j then κ else 0 * κ) • G 2 j) (by
            rintro _ ⟨j, rfl⟩
            dsimp only
            split_ifs
            exacts [s2 j, mul_smul 0 κ (G 2 j) ▸ (aux_sym_3452 2).2.2.1 (aux_sym_9718 (by simp) (aux_mem_lem_519 (s2 j)))]) _ aux_sym_2616
          (fun γ hγ => by
            have z0 : ∀ a ∈ aux_decl_65 X β.1 2, auxDef_5431 M γ (a * M.gen X γ ^ 2) ↔ β.1 (l 2 γ a) ≤ β.1 (c γ) := fun a ha => by
              simpa using hl.iff γ hγ 2 a ha 0 (by simp)
            by_cases h : γ ∈ Finset.univ.image σ
            · refine ⟨0, aux_sym_6338, ?_⟩
              rw [sub_zero, z0 _ aux_sym_2616, map_smul, smul_eq_mul, map_mul]
              exact (mul_le_of_le_one_left' aux_sym_5284).trans ((z0 _ f1).mp (f2 γ hγ (by
                rw [if_pos h]
                exact (hl.iff γ hγ 2 φ ⟨hφ.1, hφ.2.1⟩ _ ((e1 γ h).trans aux_sym_9490.le)).mp (e2 γ h))))
            obtain ⟨j, aux_sym_7167, aux_sym_4350⟩ := σ3 γ hγ (by simpa using h)
            have aux_sym_725 := (pow_pos (pos_iff_ne_zero.mpr aux_sym_5270) _).trans_le aux_sym_4350
            have aux_sym_5151 : β.1 (κ ^ (2 * dim (aux_sym_2928 Ω F) 2) / l 2 γ (κ • G 2 j) * l 2 γ ψ) ≤ 1 :=
              AuxNs1395.aux_lem_507 (by rw [map_div₀, map_pow]; exact div_le_one_of_le₀ aux_sym_4350 zero_le) (hl.le γ hγ 2 _ f1)
            refine ⟨_, aux_sym_9718 aux_sym_5151 (aux_mem_lem_519 (a := κ • G 2 j) ⟨j, by simp [aux_sym_7167]⟩), (z0 _ ?_).mpr ?_⟩
            · rw [sub_eq_add_neg, ← neg_smul]
              exact (aux_sym_3452 2).2.2.1 (aux_sym_10549 (aux_mem_lem_519 aux_sym_2616) (aux_sym_9718 (by rwa [β.1.map_neg]) (aux_mem_lem_519 (s2 j))))
            · rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_right_comm,
                div_mul_cancel₀ _ ((map_ne_zero β.1).mp aux_sym_725.ne'), sub_self, map_zero]
              exact zero_le) z hz
        rw [← add_sub_cancel f (_ * z), smul_add]
        exact aux_sym_10549 (aux_subset_lem_163 (fun _ h => aux_mem_lem_519 (.inl h)) (sp f u1 aux_sym_8753))
          (aux_sym_9718 (AuxNs1395.aux_sym_32 hE.small.2.le 2) (aux_subset_lem_163 (fun _ h => aux_mem_lem_519 (.inr h)) aux_sym_10939))) a
      rw [← hξ a _ (Submodule.smul_mem _ _ aux_sym_2616.1)] at aux_sym_9003
      rw [eq_sub_iff_add_eq.mp hψ |>.symm, map_add, map_sum]
      refine NNReal.coe_le_coe.mpr (β.1.map_add_le (g := ⟨_, (Real.exp_pos _).le⟩) (NNReal.coe_le_coe.mp ?_)
        (β.1.map_sum_le fun γ h => NNReal.coe_le_coe.mp ?_))
      · refine hy ▸ (exp_iff_lem_9 aux_sym_3129 _ _).mpr (le_trans ?_ (aux_sym_9003.trans (Real.exp_le_exp.mpr (by linarith))))
        simp only [map_smul, smul_eq_mul, map_mul, map_pow]
        exact_mod_cast (mul_le_mul_left (mul_le_mul_left (pow_le_pow_right_of_le_one' aux_sym_3657
          (show 4 + 2 * dim (aux_sym_2928 Ω F) 2 ≤ n by omega)) _) _).trans_eq (by ring)
      · have d := (hl.dual γ (sub h) 2 le_rfl).1
        rw [map_smul, smul_eq_mul, map_mul, hξ a _ d.1]
        exact (NNReal.coe_le_coe.mpr (mul_le_mul_left (e1 γ h) _)).trans ((exp_iff_lem_9 aux_sym_6643 _ _).mp
          ((pl _ d a).trans (Real.exp_le_exp.mpr (by linarith [aux_sym_3055.2]))))
    · rw [Finset.sum_image σ1.injOn, Finset.sum_range, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      have := n1 i
      refine (div_le_div₀ (by positivity) (pow_le_pow_left₀ aux_sym_3055.1.le aux_sym_2416.le 2) (by positivity) (aux_sym_6544 i)).trans
        (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (sub_le_self τ y2) (by positivity)))
      field_simp
  obtain ⟨hP, h⟩ := hd L Ω F t₀ hB X β hg s b h_step_42392 r u ξ S M P w _ (by linarith) hM hE.aux_sym_1380 (p1.trans hE.aux_sym_8482.1)
    (fun γ h h' => (hE.aux_sym_8482.2 γ (hE.aux_sym_8482.1 (p1 h))).mp (p1 h) (p1 h')) p2 hξ aux_sym_838
  refine ⟨S, M, P, w, hP, p2, ?_⟩
  rw [← hn, ← hχ, e1, ← hτ]
  have h_step_28263 : y ≤ n * (δ + η) + 2 * η := aux_sym_2778 ▸ add_le_add (mul_le_mul_of_nonneg_left aux_sym_5555.le n.cast_nonneg) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left h g2.le, mul_le_mul_of_nonneg_left h_step_28263 g2.le]

theorem aux_lem_21987 (T : AuxNs210) (g : ℕ) : linearMapFinsetSumDef_3 g 7 17 ((2 * g - 2) * (4 * dim g 2 + 5 : ℕ)) :=
  have h_step_55026 : valuationMatrixDetDef := aux_lem_16905
  have aux_sym_9457 : AuxNs226 := aux_lem_6626 T.val.pole h_step_55026
  have h_step_14146 : valuationSubmoduleLinearMapDef_2 := aux_lem_7308 T.aux_sym_6199.fld_761
  have h_step_854 : valuationMatrixDetDef_5 := aux_lem_24881
  have h_step_5160 : valuationMatrixDetDef_3 := aux_lem_17846 T.aux_sym_6199.fld_761 h_step_14146 h_step_854
  have avoid : auxDef_8943 := AuxNs4316
  have aux_sym_10588 : AuxNs4600 := aux_lem_13435 T
  have ideal : AuxNs58 := aux_decl_849 T
  have mean : AuxNs4953 := aux_lem_9026 T ideal
  have aux_sym_3186 : AuxNs5498 := aux_lem_15191 T ideal
  have aux_sym_1508 : aux_sym_1806 := aux_lem_22256 T ideal
  have h_step_30243 : auxDef_8954 := aux_lem_9618 T
  have h_step_17962 : auxDef_4240 := aux_lem_31113 T aux_sym_10588 ideal aux_sym_1508 h_step_30243
  have h_step_44358 : finsetDef_447 := aux_lem_19872 T
  have h_step_11999 : auxDef_9311 := aux_lem_8608 T
  have h_step_32389 : auxDef_2127 := aux_lem_1054 T h_step_44358 h_step_11999
  have aux_sym_10879 : AuxNs4599 := aux_lem_22033 T h_step_44358 h_step_11999 h_step_32389
  have exact : AuxNs124 := aux_lem_19387 T aux_sym_10588 ideal mean aux_sym_10879
  have h_step_8577 : auxDef_3324 := aux_lem_1999 T
  have h_step_24256 : auxDef_13754 := aux_lem_4214 T.loc.skel
  have h_step_2812 : finsetDef_326 := aux_lem_22220 T h_step_24256
  have short : AuxNs1833 := aux_lem_1935 T h_step_8577 h_step_2812
  have h_step_26899 : algHomFinsetDef_7 := aux_lem_30517 T ideal mean
  have h_step_454 : finsetDef_60 := aux_lem_28532 T
  have h_step_44901 : algHomFinsetDef_2 := aux_lem_1731 T aux_sym_10588 h_step_26899 h_step_454
  have h_step_31178 : auxDef_1427 := aux_lem_18406 T aux_sym_10588 ideal
  have aux_sym_6634 : auxDef_6577 := aux_lem_12711 T aux_sym_10588 ideal aux_sym_3186 h_step_31178
  have combine : finsetDef_43 := aux_lem_2737 T avoid aux_sym_10588 ideal h_step_17962 aux_sym_10879
  have pick : AuxNs1492 := aux_lem_23358 T aux_sym_10588 h_step_17962 combine
  have solve : auxDef_46 := aux_sym_8441 T aux_sym_10588 ideal aux_sym_6634
  have aux_sym_6721 : algHomDef_75 := aux_lem_14976 T aux_sym_10588 ideal
  have span : Span := aux_lem_31277 T aux_sym_10588 ideal pick solve aux_sym_6721
  have h_step_9868 : auxDef_2690 := aux_lem_2568 T aux_sym_10588 ideal mean exact
  have aux_sym_6019 : auxDef_3221 := aux_lem_9561 T h_step_14146 aux_sym_10588 mean
  have h_step_15490 : auxDef_9735 := aux_lem_15112 T
  have h_step_25943 : linearMapExpFinsetDef := aux_lem_6160 T aux_sym_9457 h_step_5160 aux_sym_6019 h_step_15490
  have scale : AuxStruct286 := aux_decl_797 T h_step_15490
  have colon : auxDef_110 := aux_lem_7766
  have wide : linearMapExpFinsetDef_2 := aux_lem_16663 T aux_sym_10879 h_step_44901 h_step_25943
  aux_sym_4185 T h_step_55026 aux_sym_10588 (aux_sym_5298 T aux_sym_10588 ideal mean exact) short span h_step_9868 h_step_15490 scale colon wide g

end aux_sym_5167.AuxNs6225.Loc.AuxNs2861
