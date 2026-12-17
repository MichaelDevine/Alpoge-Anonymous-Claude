module

public import Proofs.FlatCostsAndLiouville
public import Proofs.Topology.EventuallyFilterExpLe2

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249.ConvexTendstoNs

variable {P : Type} (G : AuxStruct18 P) (ι : AuxNs119 → P) (c : AuxNs119)

noncomputable def aux_sym_2999 : AuxStruct18 AuxNs119 := G.aux_sym_254 fun p => ι (c + p)

noncomputable def aux_sym_10222 (s : ℝ) : AuxStruct18 AuxNs119 :=
  ((aux_sym_2999 G ι c).aux_sym_254 fun p => s • p).aux_sym_226 |s|⁻¹ (inv_nonneg.2 (abs_nonneg s))

theorem aux_eq_lem_15352 {s : ℝ} (hs : 0 < s) (x : AuxNs835 AuxNs119) :
    (aux_sym_10222 G ι c s).val x = s⁻¹ * (aux_sym_2999 G ι c).val (aux_sym_2072 x.T fun v => s • x.y v) := by
  rw [aux_sym_10222, AuxStruct18.aux_eq_lem_1466, abs_of_pos hs]
  rfl

theorem aux_lem_20957 {O : AuxNs5159} (h : G.AuxNs462 O) (s : ℝ) : (aux_sym_10222 G ι c s).AuxNs462 O :=
  AuxStruct18.AuxNs462.aux_sym_226 (AuxStruct18.AuxNs462.aux_sym_254 (AuxStruct18.AuxNs462.aux_sym_254 h _) _) _ _

theorem aux_eq_lem_6794 {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : AuxNs835 AuxNs119) :
    (aux_sym_10222 G ι c s).val (aux_sym_2072 x.T fun v => t • x.y v) = t * (aux_sym_10222 G ι c (s * t)).val x := by
  rw [aux_eq_lem_15352 G ι c hs, aux_eq_lem_15352 G ι c (mul_pos hs ht), ← mul_assoc t, mul_inv_rev,
    mul_inv_cancel_left₀ ht.ne']
  simp only [smul_smul]

variable {ι c} {H : Set AuxNs119}

theorem eventually_mem_lem (hc : H ∈ 𝓝 c) (p : AuxNs119) : ∀ᶠ s : ℝ in 𝓝[>] 0, c + s • p ∈ H := by
  have h : Continuous fun s : ℝ => c + s • p := by fun_prop
  exact nhdsWithin_le_nhds (h.tendsto' 0 c (by simp) hc)

theorem le_of_convex_dist_lem (hH : Convex ℝ H) (hc : c ∈ H) (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q)
    (x : AuxNs835 AuxNs119) (hx : ∀ v, c + x.y v ∈ H) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    (aux_sym_2999 G ι c).val (aux_sym_2072 x.T fun v => r • x.y v) ≤ r * (aux_sym_2999 G ι c).val x := by
  have h := G.aux_decl_448 x.T (fun _ => ι c) (fun v => ι (c + x.y v)) (fun v => ι (c + r • x.y v)) hr fun v => by
    have hm : c + r • x.y v ∈ H := hH.add_smul_mem hc (hx v) hr
    rw [hι _ hc _ hm, hι _ hc _ (hx v), hι _ hm _ (hx v), dist_self_add_right, dist_self_add_right, dist_add_left,
      dist_comm, dist_eq_norm, show x.y v - r • x.y v = (1 - r) • x.y v by module, norm_smul, norm_smul,
      Real.norm_of_nonneg hr.1, Real.norm_of_nonneg (sub_nonneg.2 hr.2)]
    exact ⟨rfl, rfl⟩
  rw [G.aux_sym_10984 x.T (fun _ => ι c) fun _ _ => rfl, mul_zero, zero_add] at h
  exact h

theorem le_of_convex_dist_lem_2 (hH : Convex ℝ H) (hc : c ∈ H) (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q)
    (x : AuxNs835 AuxNs119) (hx : ∀ v, c + x.y v ∈ H) {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
    (aux_sym_10222 G ι c r).val x ≤ (aux_sym_2999 G ι c).val x := by
  rw [aux_eq_lem_15352 G ι c hr.1, inv_mul_le_iff₀ hr.1]
  exact le_of_convex_dist_lem G hH hc hι x hx ⟨hr.1.le, hr.2⟩

theorem tendsto_nhds_exists_of_convex_lem (hH : Convex ℝ H) (hc : H ∈ 𝓝 c) (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q)
    (x : AuxNs835 AuxNs119) : ∃ a, Tendsto (fun s => (aux_sym_10222 G ι c s).val x) (𝓝[>] 0) (𝓝 a) := by
  obtain ⟨s₀, hs₀, hmem⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (eventually_all.2 fun v => eventually_mem_lem hc (x.y v))
  refine ⟨_, MonotoneOn.tendsto_nhdsWithin_Ioo_right (Set.nonempty_Ioo.2 hs₀) (fun s hs t ht hst => ?_)
    ⟨0, by rintro _ ⟨s, -, rfl⟩; exact AuxStruct18.aux_sym_189 ..⟩⟩
  have hr : s / t ∈ Set.Ioc (0 : ℝ) 1 := ⟨div_pos hs.1 ht.1, (div_le_one ht.1).2 hst⟩
  have h := le_of_convex_dist_lem_2 G hH (mem_of_mem_nhds hc) hι (aux_sym_2072 x.T fun v => t • x.y v) (hmem ht) hr
  rw [aux_eq_lem_6794 G ι c hr.1 ht.1, div_mul_cancel₀ _ ht.1.ne'] at h
  show (aux_sym_10222 G ι c s).val x ≤ (aux_sym_10222 G ι c t).val x
  rwa [aux_eq_lem_15352 G ι c ht.1, le_inv_mul_iff₀ ht.1]

theorem eventually_nhds_eq_lem_10 (hc : H ∈ 𝓝 c) (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q) (p q : AuxNs119) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, (aux_sym_10222 G ι c s).d p q = dist p q := by
  filter_upwards [eventually_mem_lem hc p, eventually_mem_lem hc q, self_mem_nhdsWithin] with s hp hq hs
  rw [aux_sym_10222, aux_sym_2999, AuxStruct18.aux_eq_lem_10586, AuxStruct18.aux_eq_lem_2930, AuxStruct18.aux_eq_lem_2930, hι _ hp _ hq, dist_add_left, dist_smul₀,
    Real.norm_eq_abs, inv_mul_cancel_left₀ (abs_pos.2 (ne_of_gt hs)).ne']

theorem of_tendsto_nhds_lem_11 (F : Flat) (h : ∀ x, Tendsto (fun s => (aux_sym_10222 G ι c s).val x) (𝓝[>] 0) (𝓝 (F.val x))) :
    F.AuxNs5223 := fun x t ht => by
  rcases ht.eq_or_lt with rfl | ht
  · rw [zero_mul]
    exact F.aux_sym_10984 x.T _ fun u v => by simp
  have hmul : Tendsto (fun s : ℝ => s * t) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_mul_const t).tendsto' 0 0 (zero_mul t)).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun s hs => mul_pos hs ht⟩
  refine tendsto_nhds_unique (h _) ((((h x).comp hmul).const_mul t).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (aux_eq_lem_6794 G ι c hs ht x).symm

theorem le_of_convex_nhds_lem (hH : Convex ℝ H) (hc : H ∈ 𝓝 c) (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q) :
    ∃ F : Flat, F.AuxNs5223 ∧ (∀ O, G.AuxNs462 O → F.AuxNs462 O) ∧
      ∀ x : AuxNs835 AuxNs119, (∀ v, c + x.y v ∈ H) → F.val x ≤ (aux_sym_2999 G ι c).val x := by
  choose f hf using tendsto_nhds_exists_of_convex_lem G hH hc hι
  obtain ⟨F, rfl, aux_sym_3024⟩ := AuxStruct18.eventually_eq_of_tendsto_nhds_lem (aux_sym_10222 G ι c) f hf
  have h_step_28832 : ∀ p q, F.d p q = dist p q := fun p q =>
    tendsto_nhds_unique (AuxStruct18.tendsto_nhds_of_filter_lem_4 hf p q)
      (tendsto_const_nhds.congr' ((eventually_nhds_eq_lem_10 G hc hι p q).mono fun _ h => h.symm))
  refine ⟨⟨F, h_step_28832⟩, of_tendsto_nhds_lem_11 G _ hf, fun O hO => aux_sym_3024 O (.of_forall (aux_lem_20957 G ι c hO)),
    fun x hx => le_of_tendsto (hf x) ?_⟩
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
  exact le_of_convex_dist_lem_2 G hH (mem_of_mem_nhds hc) hι x hx hs

end aux_sym_4249.ConvexTendstoNs
