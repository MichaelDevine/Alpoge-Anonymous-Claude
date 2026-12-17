module

public import Proofs.FlatCostsAndLiouville
public import Proofs.Topology.EventuallyFilterExpLe4

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249.ConvexTendstoNs

variable {P : Type} (G : AuxStruct18 P) (ι : AuxNs119 → P) (c : AuxNs119)

noncomputable def aux_sym_2999 : AuxStruct18 AuxNs119 := G.aux_sym_254 fun p => ι (c + p)

noncomputable def aux_sym_10222 (s : ℝ) : AuxStruct18 AuxNs119 :=
  ((aux_sym_2999 G ι c).aux_sym_254 fun p => s • p).aux_sym_226 |s|⁻¹ (inv_nonneg.2 (abs_nonneg s))

theorem aux_eq_lem_15352 {s : ℝ} (hs : 0 < s) (x : AuxNs835 AuxNs119) :
    (aux_sym_10222 G ι c s).val x = s⁻¹ * (aux_sym_2999 G ι c).val (aux_sym_2072 x.T fun v => s • x.y v) := by
  rw [aux_sym_10222, AuxStruct18.aux_eq_lem_1466, abs_of_pos hs]; rfl

theorem aux_eq_lem_6794 {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : AuxNs835 AuxNs119) :
    (aux_sym_10222 G ι c s).val (aux_sym_2072 x.T fun v => t • x.y v) = t * (aux_sym_10222 G ι c (s * t)).val x := by
  simp only [aux_eq_lem_15352 G ι c hs, aux_eq_lem_15352 G ι c (mul_pos hs ht), mul_smul]
  field_simp

variable {ι c} {H : Set AuxNs119}

theorem eventually_mem_lem (hc : H ∈ 𝓝 c) (p : AuxNs119) : ∀ᶠ s : ℝ in 𝓝[>] 0, c + s • p ∈ H :=
  nhdsWithin_le_nhds <| (by fun_prop : Continuous fun s : ℝ => c + s • p).tendsto' 0 c (by simp) hc

theorem le_of_convex_dist_lem_2 (hH : Convex ℝ H) (hc : c ∈ H) (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q)
    (x : AuxNs835 AuxNs119) (hx : ∀ v, c + x.y v ∈ H) {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
    (aux_sym_10222 G ι c r).val x ≤ (aux_sym_2999 G ι c).val x := by
  have hd : ∀ v, ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
      G.d (ι (c + a • x.y v)) (ι (c + b • x.y v)) = |a - b| * ‖x.y v‖ := fun v a ha b hb => by
    rw [hι _ (hH.add_smul_mem hc (hx v) ha) _ (hH.add_smul_mem hc (hx v) hb), dist_add_left,
      dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
  have hr' := Set.Ioc_subset_Icc_self hr
  have h := G.aux_decl_448 x.T (fun v => ι (c + (0 : ℝ) • x.y v)) (fun v => ι (c + (1 : ℝ) • x.y v))
    (fun v => ι (c + r • x.y v)) hr' fun v => by
      rw [hd v 0 (by norm_num) r hr', hd v r hr' 1 (by norm_num),
        hd v 0 (by norm_num) 1 (by norm_num), abs_sub_comm r, abs_of_nonneg (sub_nonneg.2 hr.2)]
      exact ⟨by simp [abs_of_pos hr.1], by simp⟩
  rw [G.aux_sym_10984 x.T (fun v => ι (c + (0 : ℝ) • x.y v)) fun _ _ => by simp, mul_zero,
    zero_add] at h
  simp only [one_smul] at h
  rw [aux_eq_lem_15352 G ι c hr.1, inv_mul_le_iff₀ hr.1]
  exact h

theorem tendsto_nhds_exists_of_convex_lem (hH : Convex ℝ H) (hc : H ∈ 𝓝 c)
    (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q)
    (x : AuxNs835 AuxNs119) : ∃ a, Tendsto (fun s => (aux_sym_10222 G ι c s).val x) (𝓝[>] 0) (𝓝 a) := by
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (eventually_all.2 fun v => eventually_mem_lem hc (x.y v))
  have mono : MonotoneOn (fun s => (aux_sym_10222 G ι c s).val x) (Set.Ioo 0 u) := fun s hs t ht hst => by
    have := le_of_convex_dist_lem_2 G hH (mem_of_mem_nhds hc) hι (aux_sym_2072 x.T fun v => t • x.y v) (hsub ht)
      (r := s / t) ⟨div_pos hs.1 ht.1, (div_le_one ht.1).2 hst⟩
    rw [aux_eq_lem_6794 G ι c (div_pos hs.1 ht.1) ht.1, div_mul_cancel₀ _ ht.1.ne'] at this
    simp only [aux_eq_lem_15352 G ι c ht.1, le_inv_mul_iff₀ ht.1]
    exact this
  exact ⟨_, mono.tendsto_nhdsWithin_Ioo_right (Set.nonempty_Ioo.2 hu)
    ⟨0, by rintro _ ⟨s, -, rfl⟩; exact (aux_sym_10222 G ι c s).aux_sym_189 x⟩⟩

theorem eventually_nhds_eq_lem_10 (hc : H ∈ 𝓝 c) (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q)
    (p q : AuxNs119) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, (aux_sym_10222 G ι c s).d p q = dist p q := by
  filter_upwards [eventually_mem_lem hc p, eventually_mem_lem hc q, self_mem_nhdsWithin]
    with s hp hq (hs : 0 < s)
  simp only [aux_sym_10222, AuxStruct18.aux_eq_lem_10586, aux_sym_2999, AuxStruct18.aux_eq_lem_2930, hι _ hp _ hq, dist_add_left, dist_smul₀,
    Real.norm_eq_abs, abs_of_pos hs, inv_mul_cancel_left₀ hs.ne']

theorem of_tendsto_nhds_lem_11 (F : Flat)
    (h : ∀ x, Tendsto (fun s => (aux_sym_10222 G ι c s).val x) (𝓝[>] 0) (𝓝 (F.val x))) :
    F.AuxNs5223 := by
  intro x t ht
  rcases ht.eq_or_lt with rfl | ht
  · rw [zero_mul]; exact F.aux_sym_10984 x.T _ fun _ _ => by simp
  have hst : Tendsto (· * t) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨((by fun_prop : Continuous fun s : ℝ => s * t).tendsto' 0 0 (zero_mul t)).mono_left
      nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun s hs => mul_pos hs ht⟩
  refine tendsto_nhds_unique (h (aux_sym_2072 x.T fun v => t • x.y v))
    ((((h x).comp hst).const_mul t).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (aux_eq_lem_6794 G ι c hs ht x).symm

theorem le_of_convex_nhds_lem (hH : Convex ℝ H) (hc : H ∈ 𝓝 c)
    (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q) :
    ∃ F : Flat, F.AuxNs5223 ∧ (∀ O, G.AuxNs462 O → F.AuxNs462 O) ∧
      ∀ x : AuxNs835 AuxNs119, (∀ v, c + x.y v ∈ H) → F.val x ≤ (aux_sym_2999 G ι c).val x := by
  choose f hf using tendsto_nhds_exists_of_convex_lem G hH hc hι
  obtain ⟨F, rfl, hF⟩ := AuxStruct18.eventually_eq_of_tendsto_nhds_lem (aux_sym_10222 G ι c) f hf
  have aux_sym_8423 : ∀ p q, F.d p q = dist p q := fun p q => tendsto_nhds_unique (AuxStruct18.tendsto_nhds_of_filter_lem_4 hf p q)
    (tendsto_const_nhds.congr' ((eventually_nhds_eq_lem_10 G hc hι p q).mono fun _ h => h.symm))
  refine ⟨⟨F, aux_sym_8423⟩, of_tendsto_nhds_lem_11 G ⟨F, aux_sym_8423⟩ hf,
    fun O hO => hF O (.of_forall fun s =>
      AuxStruct18.AuxNs462.aux_sym_226 (AuxStruct18.AuxNs462.aux_sym_254 (AuxStruct18.AuxNs462.aux_sym_254 hO _) _) _ _),
    fun x hx => le_of_tendsto (hf x) ?_⟩
  filter_upwards [Ioc_mem_nhdsGT one_pos] with r hr
  exact le_of_convex_dist_lem_2 G hH (mem_of_mem_nhds hc) hι x hx hr

end aux_sym_4249.ConvexTendstoNs
