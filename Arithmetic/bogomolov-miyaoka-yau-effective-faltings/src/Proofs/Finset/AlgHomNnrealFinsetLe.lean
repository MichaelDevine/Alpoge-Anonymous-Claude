import Proofs.Finset.AlgHomNnrealFinsetEq2
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs2339

open Module
open scoped NNReal Classical

theorem aux_le_lem_3035 {p : Prop} {n : ℤ} (h : p → 0 ≤ n) : 0 ≤ if p then n else 0 := by
  split_ifs with hp
  exacts [h hp, le_rfl]

theorem aux_lem_20475 : auxDef_12088 := by
  intro G K W hSt hBD L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ h2 hg aux_sym_8036
  have hC := G.aux_sym_5632
  have hV := hM.toAuxStruct159
  obtain ⟨f1, f2, -, aux_sym_9157⟩ := (K.skel L S).2.2.2.1 β hβ h2
  have tt := (aux_sym_9157 _ (S.aux_sym_1375.mpr f1)).mpr (.inr rfl)
  obtain ⟨s, H, s0, s1, s2, H0, H1, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ := hBD L Ω F t hB X b S M hM β hβ h2 aux_sym_8036
  have st := hSt L Ω F t hB X b S M hM β hβ h2.le
  unfold AuxStruct121.AuxNs4866
  generalize S.aux_sym_3399 β = φ at *
  have aux_sym_490 : ∀ δ ∈ S.aux_decl_114, M.aux_sym_2528 s H δ ≠ 0 := fun δ hδ => by
    have : M.v δ.1 ((s δ.1)⁻¹ • H δ) = 1 := by
      rw [hV.aux_eq_lem_1998, (H0 δ hδ).2, map_inv₀, inv_mul_cancel₀ ((map_ne_zero _).mpr (s0 _))]
    exact (hV.aux_iff_lem_2068 this.le).mp this
  have n1 := S.aux_sym_1375.mpr hβ
  have aux_sym_6544 := S.aux_sym_1375.mpr f1
  have ne : S.aux_sym_2786 φ ≠ S.aux_sym_2786 β := fun h => f2 (S.aux_sym_9172 h)
  obtain ⟨u, u0, u1, aux_sym_8753, aux_sym_10939⟩ : ∃ u : ∀ i, S.K i, (∀ i, i ≠ (S.aux_sym_2786 β).1 → u i = 0) ∧
      (S.aux_sym_2786 β).2.aux_sym_61 (u (S.aux_sym_2786 β).1) = -1 ∧ (S.aux_sym_2786 φ).2.aux_sym_61 (u (S.aux_sym_2786 φ).1) = 1 ∧
      ∀ δ ∉ S.aux_decl_114, δ.1 = (S.aux_sym_2786 β).1 → δ.2.aux_sym_61 (u δ.1) = 0 := by
    clear aux_sym_6691 aux_sym_5404 st aux_sym_9157 h2
    generalize S.aux_sym_2786 β = ψ at *
    generalize S.aux_sym_2786 φ = χ at *
    obtain ⟨i, Q⟩ := ψ
    obtain ⟨_, P⟩ := χ
    obtain rfl := tt
    obtain ⟨T, t1, t2, aux_sym_9222, -⟩ := hC.fld_1930 L _ P Q hg fun h => ne (h ▸ rfl)
    refine ⟨Pi.single _ T, fun j hj => Pi.single_eq_of_ne hj _, by simpa using t2, by simpa using t1, ?_⟩
    rintro ⟨_, R⟩ hR rfl
    simpa using aux_sym_9222 R (fun h => hR (h ▸ aux_sym_6544)) fun h => hR (h ▸ n1)
  have unit : ∀ δ ∈ S.aux_decl_114, δ.1 = (S.aux_sym_2786 β).1 → u δ.1 * M.aux_sym_2528 s H δ ≠ 0 ∧ δ.2.aux_sym_61 (u δ.1 * M.aux_sym_2528 s H δ) = 0 := by
    intro δ hδ h
    have nz : ∀ {γ : S.aux_sym_10325}, γ.2.aux_sym_61 (u γ.1) ≠ 0 → u γ.1 ≠ 0 := fun h e => h (by rw [e, aux_sym_9762.aux_sym_210])
    rcases (aux_sym_9157 δ hδ).mp h with rfl | rfl <;>
      exact ⟨mul_ne_zero (nz (by omega)) (aux_sym_490 _ hδ), by rw [hC.aux_sym_7194 _ _ _ _ _ (nz (by omega)) (aux_sym_490 _ hδ)]; omega⟩
  let c : S.aux_sym_10325 → L := fun δ => δ.2.val (u δ.1 * M.aux_sym_2528 s H δ)
  obtain ⟨y₁, hy⟩ := approx hC S S.aux_decl_114 (fun δ => algebraMap L _ (c (S.aux_sym_2786 δ)) / M.aux_sym_2528 s H δ)
    fun δ => 1 - δ.2.aux_sym_61 (M.aux_sym_2528 s H δ)
  let y : ∀ i, S.K i := fun i => if i = (S.aux_sym_2786 β).1 then u i else y₁ i
  have off : ∀ δ ∈ S.aux_decl_114, δ.1 ≠ (S.aux_sym_2786 β).1 →
      (δ.2.aux_decl_218 0 (y δ.1 * M.aux_sym_2528 s H δ) ∧ δ.2.val (y δ.1 * M.aux_sym_2528 s H δ) = c (S.aux_sym_2786 δ)) ∧ c δ = 0 := fun δ hδ h => by
    refine ⟨eq_of_alg_hom_lem_257 hC _ ?_, (eq_of_alg_hom_lem_257 hC δ.2 (.inl (by rw [u0 _ h]; simp))).2⟩
    have := δ.2.aux_sym_1014 hC.aux_sym_7194 (hy δ hδ) (.inr (le_refl (δ.2.aux_sym_61 (M.aux_sym_2528 s H δ))))
    rwa [sub_add_cancel, sub_mul, div_mul_cancel₀ _ (aux_sym_490 δ hδ), ← show y δ.1 = y₁ δ.1 from if_neg h] at this
  have on : ∀ δ : S.aux_sym_10325, δ.1 = (S.aux_sym_2786 β).1 → y δ.1 = u δ.1 := fun δ h => if_pos h
  have ap : S.AuxNs2807 {(S.aux_sym_2786 β).1} := fun γ hγ h1 h2 => S.other γ (S.aux_iff_lem_1779.mp hγ) (h2.trans h1.symm)
  obtain ⟨a, a1, a2, a3⟩ := W.twist L Ω F t hB X b S M hM s H {(S.aux_sym_2786 β).1} ∅ y s0 H0 ap
    (by
      rintro _ rfl
      rw [hg, show S.aux_decl_114.filter (·.1 = (S.aux_sym_2786 β).1) = {S.aux_sym_2786 φ, S.aux_sym_2786 β} from ?_, Finset.sum_pair ne, aux_sym_6691, aux_sym_5404]
      · norm_num
      ext γ
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun h => ((aux_sym_9157 γ h.1).mp h.2).symm, ?_⟩
      rintro (rfl | rfl)
      exacts [⟨aux_sym_6544, tt⟩, ⟨n1, rfl⟩])
    (fun δ hδ => by
      have aux_sym_5513 := S.aux_sym_1375.mpr hδ
      by_cases h1 : δ.1 = (S.aux_sym_2786 β).1
      · rw [(off _ aux_sym_5513 (ap δ hδ h1)).1.2, S.aux_sym_5386, on δ h1]
        exact ⟨.inr (unit δ hδ h1).2.ge, rfl⟩
      refine ⟨(off δ hδ h1).1.1, (off δ hδ h1).1.2.trans ?_⟩
      by_cases h3 : (S.aux_sym_2786 δ).1 = (S.aux_sym_2786 β).1
      · rw [on _ h3]
      · rw [(off _ aux_sym_5513 h3).1.2, S.aux_sym_5386, (off _ aux_sym_5513 h3).2, (off δ hδ h1).2])
    fun δ hδ h => have h := h.resolve_right (Finset.notMem_empty δ)
      .inr (on δ h ▸ (aux_sym_10939 δ hδ h).ge)
  have aux_sym_1207 : ∀ δ ∈ S.aux_decl_114, (S.aux_sym_2786 δ).1 = (S.aux_sym_2786 β).1 → M.v δ.1 (s δ.1 • a) = 1 ∧
      δ.2.aux_sym_61 (M.red δ.1 (s δ.1 • a)) = -δ.2.aux_sym_61 (M.aux_sym_2528 s H δ) := fun δ hδ h => by
    obtain ⟨⟨h1, h3⟩, -⟩ := off δ hδ fun e => ap δ hδ e h
    obtain ⟨h4, h5⟩ := unit _ (S.aux_sym_1375.mpr hδ) h
    have aux_sym_10106 := h3.trans_ne (((S.aux_sym_2786 δ).2.aux_iff_lem_31 hC h4 (.inr h5.ge)).mpr h5)
    have h7 : y δ.1 * M.aux_sym_2528 s H δ ≠ 0 := fun e => aux_sym_10106 ((δ.2.aux_iff_lem_8 hC h1).mpr (.inl e))
    have h_step_21241 := (δ.2.aux_iff_lem_31 hC h7 h1).mp aux_sym_10106
    rw [hC.aux_sym_7194 _ _ _ _ _ (left_ne_zero_of_mul h7) (aux_sym_490 δ hδ), ← (a1 _).2] at h_step_21241
    exact ⟨(hV.aux_iff_lem_2068 (a1 _).1).mpr ((a1 _).2 ▸ left_ne_zero_of_mul h7), by omega⟩
  obtain ⟨p1, p2⟩ := aux_sym_1207 β hβ rfl
  obtain ⟨aux_sym_1323, aux_sym_1492⟩ := aux_sym_1207 φ f1 tt
  have z : aux_decl_108 (M.aux_sym_348 (S.aux_sym_2786 β).1) a = 0 := (st a _ _ p1 aux_sym_1323).trans (by rw [if_pos f2]; omega)
  rw [s1, one_smul] at p1 p2
  have a0 : a ≠ 0 := fun h => by simp [h] at p1
  have reg : ∀ x, M.aux_sym_348 (S.aux_sym_2786 β).1 x → 0 ≤ x.aux_sym_61 a := by
    rintro x ⟨γ, h1, h3⟩
    by_cases hγ : γ ∈ S.aux_decl_114
    swap
    · exact (a3 γ hγ (.inl h1) x h3).resolve_left a0
    have A : ∀ δ ∈ S.aux_decl_114, M.Over x δ → x.aux_sym_61 (H δ) = 0 → 0 ≤ x.aux_sym_61 a := fun δ hδ h4 h5 => by
      have h0 : H δ ≠ 0 := fun e => s0 δ.1 (by simpa [e] using (H0 δ hδ).2.symm)
      have := (a2 δ hδ x h4).resolve_left (mul_ne_zero a0 h0)
      rwa [hC.aux_sym_7194 _ _ _ _ _ a0 h0, h5, add_zero] at this
    rcases (aux_sym_9157 γ hγ).mp h1 with rfl | rfl <;> rw [M.aux_sym_5876] at h3
    exacts [A β hβ h3 ((H1 x).1 h3), A φ f1 h3 ((H1 x).2 h3)]
  have none : ∀ x, M.aux_sym_348 (S.aux_sym_2786 β).1 x → x.aux_sym_61 a = 0 := fun x hx => by
    by_contra h
    rw [sum_eq_of_finset_lem_54 _ a (hC.fld_2726 Ω F a a0).toFinset fun x _ h => by simpa using h,
      Finset.sum_eq_zero_iff_of_nonneg fun x _ => aux_le_lem_3035 (reg x)] at z
    exact h (by simpa [hx] using z x (by simpa using h))
  refine ⟨a, (s φ.1 • a)⁻¹, (s φ.1)⁻¹, ⟨fun x hx => .inr (reg x hx), p1, by omega⟩, ⟨fun x hx => ?_, ?_, ?_⟩,
    inv_ne_zero (s0 _), by rw [map_inv₀, aux_eq_lem_503, s2, neg_neg], ?_⟩
  · refine x.aux_lem_32867 hC (smul_ne_zero (s0 _) a0) ?_
    rw [Algebra.smul_def, x.alg_hom_eq_lem_51 hC.aux_sym_7194 hC.fld_124 (s0 _), none x (tt ▸ hx)]
  · rw [map_inv₀, aux_sym_1323, inv_one]
  · rw [hV.aux_eq_lem_11444 aux_sym_1323, φ.2.aux_eq_lem_15486 hC.aux_sym_7194 ((hV.aux_iff_lem_2068 aux_sym_1323.le).mp aux_sym_1323)]
    omega
  · rw [smul_inv₀, mul_smul_comm, mul_inv_cancel₀ a0, Algebra.algebraMap_eq_smul_one]

end aux_sym_5167.AuxNs6291.AuxNs2339
