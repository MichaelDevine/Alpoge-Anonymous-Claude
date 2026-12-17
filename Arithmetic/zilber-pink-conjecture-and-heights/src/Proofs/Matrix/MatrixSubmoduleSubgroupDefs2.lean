import Proofs.MvPolynomial.MvpolyMatrixFinrank45
import Proofs.Matrix.MatrixSubmoduleSubgroupSubset
import Proofs.MvPolynomial.MvpolyPolyMatrixDefs2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_9538
open Matrix Set aux_sym_6671.AuxStruct23
open AuxNs383.aux_sym_5238 (aux_sym_9434 aux_subset_lem_65 AuxStruct27)
open aux_sym_9078.F (aux_sym_4243 AuxStruct322 auxDef_10868)

structure aux_sym_6649 : Prop where
  n1 : aux_sym_9078.F.aux_sym_10678
  aux_sym_5336 : aux_sym_9078.F.AuxNs249
  aux_sym_5555 : aux_sym_9078.F.AuxNs452
  aux_sym_6806 : aux_sym_9078.F.aux_sym_8323
  aux_sym_3657 : aux_sym_9078.F.aux_sym_5953
  p2 : aux_sym_9078.F.aux_sym_3199
  aux_sym_838 : aux_sym_9078.F.aux_sym_7320
  aux_sym_2364 : aux_sym_9078.F.aux_sym_2948
  aux_sym_8279 : aux_sym_9078.F.aux_sym_9809
  tr : aux_sym_9078.F.aux_sym_10769
  aux_sym_1524 : aux_sym_9078.F.auxDef_11238
  a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3
  lv : F.aux_sym_3085
  aux_sym_10256 : F.aux_sym_3740
  aux_sym_5791 : F.aux_sym_10759
  aux_sym_5655 : F.AuxNs5713
  aux_sym_9088 : F.AuxNs5361
  aux_sym_6849 : F.aux_sym_11004
  aux_sym_1033 : F.auxDef_6035
  t0 : F.auxDef_4846
  ch : N.aux_sym_8136
  aux_sym_10261 : auxDef_369
  al : auxDef_9491
  aux_sym_10622 : auxDef_4396
  re : auxDef_12687
  aux_sym_2767 : auxDef_1901
  spec : auxDef_10148
  aux_sym_9982 : auxDef_13616
  ho : complexContinuousNormDef_2
  aux_sym_6886 : auxDef_11677
  fr : auxDef_9268
  aux_sym_4243 : auxDef_12162
  sp : auxDef_12418
  nu : AuxNs1720
  aux_sym_9240 : aux_sym_2902.auxDef_3615
  aux_sym_10448 : aux_sym_2902.aux_sym_5618
  aux_sym_9828 : aux_sym_2902.auxDef_11408

section
variable {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {aux_sym_1043 : Set A → Prop} {V W S : Set A} (n1 : aux_sym_9078.F.aux_sym_10678) (n : AuxStruct322 X 𝓕)
theorem aux_le_lem_2222 (s : aux_sym_1043 S) (l : W ⊆ S) : aux_sym_9078.F.aux_sym_3781 X 𝓕 aux_sym_1043 W ≤ aux_sym_9078.F.dim X 𝓕 S - aux_sym_9078.F.dim X 𝓕 W :=
  sub_le_sub_right (Int.ofNat_le.2 (Nat.sInf_le (Exists.intro S ⟨s, l, rfl⟩))) _
include n1 n
theorem aux_lem_33095 (l : W ⊆ V) : aux_sym_9078.F.dim X 𝓕 W ≤ aux_sym_9078.F.dim X 𝓕 V := (n1 _ _ _ n).2.2.2.1 _ _ l
theorem aux_sym_3261 (a : aux_sym_9078.F.auxDef_14139 X 𝓕 W) (b : aux_sym_9078.F.auxDef_14139 X 𝓕 V) (l : W ⊆ V) (d : aux_sym_9078.F.dim X 𝓕 V ≤ aux_sym_9078.F.dim X 𝓕 W) :
    W = V := by_contra fun z => d.not_gt (((n1 _ _ _ n).2.2.2.2 W a).2 V b (l.ssubset_of_ne z))
theorem aux_lem_29336 (h : IsLeast {S | aux_sym_1043 S ∧ W ⊆ S} S) : aux_sym_9078.F.aux_sym_3781 X 𝓕 aux_sym_1043 W = aux_sym_9078.F.dim X 𝓕 S - aux_sym_9078.F.dim X 𝓕 W :=
  congrArg (fun m : ℕ => (m : ℤ) - _) (IsLeast.csInf_eq ⟨⟨S, h.1.1, h.1.2, rfl⟩, fun _ ⟨_, a, b, e⟩ => e ▸ aux_lem_33095 n1 n (h.2 ⟨a, b⟩)⟩)
theorem aux_le_lem_9893 (w : aux_sym_9078.F.auxDef_14139 X 𝓕 W) (l : W ⊆ V) :
    ∃ Y, aux_sym_9078.F.auxDef_1201 X 𝓕 aux_sym_1043 V Y ∧ W ⊆ Y ∧ aux_sym_9078.F.aux_sym_3781 X 𝓕 aux_sym_1043 Y ≤ aux_sym_9078.F.aux_sym_3781 X 𝓕 aux_sym_1043 W := by
  obtain ⟨Y, ⟨a, b, c, d⟩, e⟩ := Nat.sSup_mem (s := aux_sym_9078.F.dim X 𝓕 '' {Y | aux_sym_9078.F.auxDef_14139 X 𝓕 Y ∧ Y ⊆ V ∧ W ⊆ Y ∧
    aux_sym_9078.F.aux_sym_3781 X 𝓕 aux_sym_1043 Y ≤ aux_sym_9078.F.aux_sym_3781 X 𝓕 aux_sym_1043 W}) ⟨_, W, ⟨w, l, subset_rfl, le_rfl⟩, rfl⟩
    ⟨_, forall_mem_image.2 fun Y y => aux_lem_33095 n1 n y.2.1⟩
  refine ⟨Y, ⟨a, b, fun Z z u v => d.trans_lt (not_le.1 fun t => ?_)⟩, c, d⟩
  exact (((n1 _ _ _ n).2.2.2.2 Y a).2 Z z u).not_ge (e ▸ le_csSup ⟨_, forall_mem_image.2 fun Y y => aux_lem_33095 n1 n y.2.1⟩
    ⟨Z, ⟨z, v, c.trans u.1, t⟩, rfl⟩)
theorem aux_sym_90 (v : aux_sym_9078.F.auxDef_14139 X 𝓕 V) (f : {W | aux_sym_9078.F.auxDef_1201 X 𝓕 aux_sym_1043 V W}.Finite) : ∃ Z, aux_sym_9078.F.aux_sym_223 X 𝓕 Z ∧ ¬ V ⊆ Z ∧
    ∀ W, aux_sym_9078.F.auxDef_14139 X 𝓕 W → W ⊆ V → ¬ W ⊆ Z → aux_sym_9078.F.aux_sym_3781 X 𝓕 aux_sym_1043 V ≤ aux_sym_9078.F.aux_sym_3781 X 𝓕 aux_sym_1043 W := by
  obtain ⟨a, b⟩ := (n1 _ _ _ n).2.2.1 _ (f.inter_of_left {W | W ≠ V}) fun _ u => u.1.1.1
  refine ⟨_, a, fun u => ?_, fun W w l z => ?_⟩
  · obtain ⟨Y, y, u⟩ := b V v u
    exact y.2 (y.1.2.1.antisymm u)
  · obtain ⟨Y, y, c, d⟩ := aux_le_lem_9893 n1 n (aux_sym_1043 := aux_sym_1043) w l
    exact (by_contra fun t => z (subset_sUnion_of_subset _ _ c ⟨y, t⟩) : Y = V) ▸ d
end

structure AuxNs34 (D : AuxStruct54) (Γ : Subgroup (aux_sym_5527 D.n)) (𝓕 : Set (aux_sym_3583 D.n ℝ → ℂ)) : Prop where
  ar : AuxNs326 D.L D.y₀ Γ
  g1 : Γ ≤ D.aux_sym_5807 1
  e : aux_sym_223 D.L D.y₀ Γ = aux_sym_9078.F.aux_sym_223 D.X 𝓕
  cl : ∀ W, aux_sym_9078.F.aux_sym_223 D.X 𝓕 W ↔ aux_sym_9078.F.aux_sym_223 D.X D.aux_sym_4913 W ∧ aux_sym_1032 Γ W = W
  n : AuxStruct322 D.X 𝓕
  gen : AuxStruct27 D.X 𝓕
  aux_sym_4565 : ∀ U y, D.aux_sym_5787 U y → aux_sym_9078.F.auxDef_14139 D.X 𝓕 (aux_sym_1032 Γ (D.aux_sym_179 U y)) ∧ aux_sym_9078.F.dim D.X 𝓕 (aux_sym_1032 Γ (D.aux_sym_179 U y)) = D.aux_sym_5355 U y

variable {D : AuxStruct54} {Γ : Subgroup (aux_sym_5527 D.n)} {𝓕 𝓕' : Set (aux_sym_3583 D.n ℝ → ℂ)} {V W S : Set (aux_sym_3583 D.n ℝ)} {p : aux_sym_3583 D.n ℝ} {U : aux_sym_5898 D.n}
theorem AuxNs34.congr (h : AuxNs34 D Γ 𝓕) (c : ∀ W, aux_sym_9078.F.aux_sym_223 D.X 𝓕' W ↔ aux_sym_9078.F.aux_sym_223 D.X D.aux_sym_4913 W ∧ aux_sym_1032 Γ W = W) : AuxNs34 D Γ 𝓕' := by
  have e : aux_sym_9078.F.aux_sym_223 D.X 𝓕 = aux_sym_9078.F.aux_sym_223 D.X 𝓕' := funext fun W => propext ((h.cl W).trans (c W).symm)
  obtain ⟨a, b, d, -, ⟨n1, aux_sym_6544, aux_sym_1186, aux_sym_9071⟩, g, l⟩ := h
  unfold aux_sym_9078.F.aux_decl_20 aux_sym_9078.F.auxDef_14139 at aux_sym_9071
  unfold AuxStruct27 aux_sym_9078.F.auxDef_14139 at g
  unfold aux_sym_9078.F.dim aux_sym_9078.F.aux_decl_20 aux_sym_9078.F.auxDef_14139 at l
  rw [e] at d n1 aux_sym_6544 aux_sym_1186 aux_sym_9071 g l
  exact ⟨a, b, d, c, ⟨n1, aux_sym_6544, aux_sym_1186, aux_sym_9071⟩, g, l⟩
theorem aux_sym_5190 (v : aux_sym_6649) (ar : AuxNs326 D.L D.y₀ Γ) : AuxNs34 D Γ (aux_sym_3597 D Γ) := by
  obtain ⟨r, θ, 𝒯, B⟩ := v.aux_sym_10261 D 3 three_pos dvd_rfl
  obtain ⟨Λ, g1, aux_sym_2187, le, aux_sym_4912, nm, c, c', n0, n, gen, sp, e⟩ := aux_sym_6199 v.n1 v.aux_sym_6806 v.p2 v.lv v.aux_sym_10622 v.aux_sym_9982 v.ho v.aux_sym_6886 v.aux_sym_4243 v.sp B ar
  refine ⟨ar, g1, e, (v.aux_sym_6886 D Γ g1).2.1, ⟨(c'.cl _).2 ⟨n.empty, AuxNs383.aux_sym_5238.aux_eq_lem_5006⟩, fun Y Z y z => (c'.cl _).2
    ⟨n.union _ _ ((c'.cl _).1 y).1 ((c'.cl _).1 z).1, by rw [AuxNs383.aux_sym_5238.aux_eq_lem_2593, ((c'.cl _).1 y).2, ((c'.cl _).1 z).2]⟩,
    fun 𝒞 a b => n.wf 𝒞 a fun Y y => ((c'.cl _).1 (b Y y)).1, ?_⟩, fun V w 𝒵 a b u => ?_, fun U y u => ?_⟩
  · rw [AuxNs383.aux_sym_5238.aux_eq_lem_3999 c'.cl v.n1 n c'.act c'.aux_sym_6762 (AuxNs383.aux_sym_5238.aux_subset_lem_46 c'.act subset_rfl)]
    exact n.bdd
  · obtain ⟨Y, y, rfl⟩ := AuxNs383.aux_sym_5238.aux_eq_lem_5853 c'.cl v.n1 n c'.act c'.aux_sym_6762 w
    obtain ⟨Z, z, l⟩ := gen Y y 𝒵 a (fun Z z => ((c'.cl _).1 (b Z z)).1)
      ((AuxNs383.aux_sym_5238.aux_sym_11011 c'.act (aux_subset_lem_65 y.1)).trans u)
    exact ⟨Z, z, (AuxNs383.aux_sym_5238.aux_lem_3310 l).trans ((c'.cl _).1 (b Z z)).2.le⟩
  · have a := c'.aux_sym_60 (sp U y u)
    have b := AuxNs383.aux_sym_5238.aux_eq_lem_2910 c'.cl v.n1 n c'.act c'.aux_sym_6762 (sp U y u)
    rw [← AuxNs383.aux_sym_5238.aux_eq_lem_2910 c.cl v.n1 n c.act c.aux_sym_6762 (sp U y u), aux_sym_4919, aux_sym_4919, aux_lem_19605 le, aux_lem_19605 aux_sym_4912,
      (v.al D 3 _ θ 𝒯 three_pos dvd_rfl B U y u).2] at b
    rw [aux_sym_4919, aux_lem_19605 le] at a
    exact ⟨a, b⟩
theorem aux_sym_4329 (lv : F.aux_sym_3085) (f : aux_sym_929 D 1 Γ) : AuxNs326 D.L D.y₀ Γ := by
  have := f.2
  refine ⟨fun _ g => aux_decl_416 lv (f.1 g), _, finite_range fun a : D.aux_sym_5807 1 ⧸ Γ.subgroupOf (D.aux_sym_5807 1) => a.out.1, fun γ g => ?_⟩
  obtain ⟨ρ, e⟩ := QuotientGroup.mk_out_eq_mul (Γ.subgroupOf (D.aux_sym_5807 1)) ⟨γ, aux_mem_lem_1826 lv g⟩
  exact ⟨_, ⟨_, congrArg Subtype.val e⟩, by simpa using Γ.inv_mem ρ.2⟩
theorem aux_sym_862 (v : aux_sym_6649) {κ : Type} [Fintype κ] {θ : aux_sym_3583 D.n ℝ → κ → ℂ} {𝒯} (B : D.Base 3 θ 𝒯) : AuxNs34 D (D.aux_sym_5807 3) (aux_sym_4243 θ) :=
  (aux_sym_5190 v (aux_sym_4329 v.lv ((v.aux_sym_9982 D).1 3 three_pos))).congr (v.aux_sym_10622 D 3 _ θ 𝒯 three_pos dvd_rfl B)

instance : Countable (aux_sym_5898 D.n) := Function.Surjective.countable
  (f := fun s : Finset (aux_sym_3583 D.n ℚ) => Submodule.span ℚ (s : Set (aux_sym_3583 D.n ℚ))) fun U => IsNoetherian.noetherian U
theorem aux_subset_lem_64 (l : W ⊆ V) : aux_sym_1032 Γ W ⊆ aux_sym_1032 Γ V := fun _ ⟨γ, g, x, u, e⟩ => ⟨γ, g, x, l u, e⟩
theorem aux_eq_lem_8051 {γ} (g : γ ∈ Γ) (W : Set (aux_sym_3583 D.n ℝ)) : aux_sym_1032 Γ (aux_sym_47 γ '' W) = aux_sym_1032 Γ W := Subset.antisymm
  (by rintro _ ⟨δ, d, _, ⟨x, u, rfl⟩, rfl⟩; exact ⟨_, mul_mem d g, x, u, (aux_sym_10662 _ _ x).symm⟩)
  (by rintro _ ⟨δ, d, x, u, rfl⟩; exact ⟨_, mul_mem d (inv_mem g), _, ⟨x, u, rfl⟩, by rw [aux_sym_10662, aux_sym_3653]⟩)
theorem aux_lem_2528 {n : ℕ} : aux_sym_4713 (⊥ : aux_sym_5898 n) = ⊥ := eq_bot_iff.2 (L.aux_lem_31391.2 fun x u => by
  rw [(Submodule.mem_bot ℚ).1 u]; exact funext fun _ => Rat.cast_zero)
theorem aux_lem_18342 (u : p ∈ D.X) : D.aux_sym_5787 ⊥ p ∧ D.aux_sym_179 ⊥ p = {p} ∧ D.aux_sym_5355 ⊥ p = 0 :=
  ⟨⟨u, fun _ _ _ v => by rw [(Submodule.mem_bot ℚ).1 v, mulVec_zero]; rfl, fun x v => by
    rw [(Submodule.mem_bot ℝ).1 (aux_lem_2528.le (L.aux_sym_7515 v)), mulVec_zero]; exact zero_mem _⟩,
  Set.ext fun x => ⟨fun a => sub_eq_zero.1 (aux_lem_2528.le a.2), fun a => by rw [show x = p from a]; exact ⟨u, by simp⟩⟩,
  by rw [AuxStruct54.aux_sym_5355, aux_lem_2528, bot_inf_eq, finrank_bot]⟩
theorem aux_le_lem_9829 {U' : aux_sym_5898 D.n} (l : U ≤ U') : D.aux_sym_5355 U p ≤ D.aux_sym_5355 U' p :=
  Nat.div_le_div_right (Submodule.finrank_mono (inf_le_inf_right _ (L.aux_sym_2070.2 l)))
theorem aux_le_lem_7911 (h : D.aux_sym_7570 U p) : D.aux_decl_364 p ≤ U := sInf_le h.2
theorem aux_lem_29455 (h : D.aux_sym_7570 U p) : AuxNs5216 D.L D.y₀ Γ (aux_sym_1032 Γ (D.aux_sym_179 U p)) :=
  ⟨U, h.2.1, ⟨p, h.1, h.2.2⟩, congrArg (aux_sym_1032 Γ) (aux_lem_13982 h).2.symm⟩
theorem aux_eq_lem_1285 : aux_decl_55 D.L D.y₀ Γ = fun U y => aux_sym_1032 Γ (D.aux_sym_179 U y) := funext fun _ => funext fun _ => Set.ext fun _ =>
  ⟨fun ⟨γ, g, x, a, b, e⟩ => ⟨γ, g, x, ⟨a, b⟩, e⟩, fun ⟨γ, g, x, a, e⟩ => ⟨γ, g, x, a.1, a.2, e⟩⟩

namespace AuxNs34
variable (h : AuxNs34 D Γ 𝓕)
include h
theorem aux_decl_130 (w : aux_sym_9078.F.aux_sym_223 D.X 𝓕 W) {γ} (g : γ ∈ Γ) (u : p ∈ W) : aux_sym_47 γ p ∈ W := of_subgroup_lem_10.1 ((h.cl W).1 w).2 γ g p u
theorem aux_subset_lem_149 (w : aux_sym_9078.F.aux_sym_223 D.X 𝓕 W) (l : V ⊆ W) : aux_sym_1032 Γ V ⊆ W := (aux_subset_lem_64 l).trans ((h.cl W).1 w).2.le
theorem aux_sym_283 (u : p ∈ D.X) : aux_sym_9078.F.auxDef_14139 D.X 𝓕 (aux_sym_1032 Γ {p}) ∧ aux_sym_9078.F.dim D.X 𝓕 (aux_sym_1032 Γ {p}) = 0 := by
  have := h.aux_sym_4565 ⊥ p (aux_lem_18342 u).1
  rwa [(aux_lem_18342 u).2.1, (aux_lem_18342 u).2.2] at this
theorem opt (zp : auxDef_11364) : aux_sym_9078.F.auxDef_7149 D.X 𝓕 (AuxNs5216 D.L D.y₀ Γ) := by
  have := (zp D.n D.L D.y₀ Γ D.mem h.ar).2.1
  unfold auxDef_1201 aux_sym_3781 dim aux_decl_20 auxDef_14139 at this
  rw [h.e] at this
  exact this
variable (v : aux_sym_6649)
include v
theorem aux_eq_lem_335 (s : AuxNs5216 D.L D.y₀ Γ S) (u : p ∈ S) : ∃ U, D.aux_sym_7570 U p ∧ S = aux_sym_1032 Γ (D.aux_sym_179 U p) := by
  obtain ⟨U, a, -, rfl⟩ := s
  obtain ⟨γ, g, x, t, rfl⟩ := u
  obtain ⟨U', a', e⟩ := aux_eq_lem_7843 v.lv (h.g1 g) a
  have b : D.aux_sym_7570 U' (aux_sym_47 γ x) := let k := e.le ⟨x, t, rfl⟩; ⟨k.1, a', k.2⟩
  exact ⟨U', b, by rw [← (aux_lem_13982 b).2, ← e, aux_eq_lem_8051 g]; rfl⟩
theorem aux_sym_218 (u : p ∈ D.X) : IsLeast {S | AuxNs5216 D.L D.y₀ Γ S ∧ p ∈ S} (aux_sym_1032 Γ (D.aux_sym_179 (D.aux_decl_364 p) p)) :=
  ⟨⟨aux_lem_29455 (L.aux_lem_32166 u), subset_of_subgroup_lem_4 _ _ (aux_mem_lem_1481 (L.aux_lem_4423 (L.aux_lem_32166 u)))⟩, fun _ s =>
    let ⟨_, a, e⟩ := h.aux_eq_lem_335 v s.1 s.2; e ▸ aux_subset_lem_64 fun _ t => ⟨t.1, L.aux_sym_2070.2 (aux_le_lem_7911 a) t.2⟩⟩
theorem snd : auxDef_10868 D.X 𝓕 (AuxNs5216 D.L D.y₀ Γ) := AuxNs383.aux_sym_5238.aux_sym_218 h.gen
  ((countable_range fun U => aux_sym_1032 Γ (aux_sym_108 D.L D.y₀ U)).mono fun _ h => h.imp fun _ e => e.2.2.symm)
  (fun _ s => let ⟨_, _, ⟨_, b⟩, e⟩ := id s; let ⟨U, a, e⟩ := h.aux_eq_lem_335 v s (e.ge (subset_of_subgroup_lem_4 _ _ b)); e ▸ (h.aux_sym_4565 U _ (L.aux_lem_4423 a)).1)
  fun _ u => ⟨_, h.aux_sym_218 v u⟩
theorem aux_lem_26632 (s : AuxNs5216 D.L D.y₀ Γ S) (u : p ∈ S) : D.sd p ≤ aux_sym_9078.F.dim D.X 𝓕 S := by
  obtain ⟨U, a, rfl⟩ := h.aux_eq_lem_335 v s u
  exact (aux_le_lem_9829 (aux_le_lem_7911 a)).trans (h.aux_sym_4565 U p (L.aux_lem_4423 a)).2.ge
theorem aux_sym_90 (zp : auxDef_11364) (w : aux_sym_9078.F.auxDef_14139 D.X 𝓕 V) : ∃ Z, aux_sym_9078.F.aux_sym_223 D.X 𝓕 Z ∧ ¬ V ⊆ Z ∧
    ∀ p ∈ V, p ∉ Z → aux_sym_9078.F.aux_sym_3781 D.X 𝓕 (AuxNs5216 D.L D.y₀ Γ) V ≤ D.sd p := by
  obtain ⟨Z, a, b, c⟩ := aux_sym_9538.aux_sym_90 v.n1 h.n w (h.opt zp V w)
  refine ⟨Z, a, b, fun p u z => ?_⟩
  have x := aux_subset_lem_65 w.1 u
  have k := h.aux_sym_4565 _ p (L.aux_lem_4423 (L.aux_lem_32166 x))
  have := (c _ (h.aux_sym_283 x).1 (h.aux_subset_lem_149 w.1 (singleton_subset_iff.2 u)) fun t => z (t (subset_of_subgroup_lem_4 _ _ rfl))).trans
    (aux_le_lem_2222 (h.aux_sym_218 v x).1.1 (h.aux_subset_lem_149 k.1.1 (singleton_subset_iff.2 (h.aux_sym_218 v x).1.2)))
  rw [k.2, (h.aux_sym_283 x).2] at this
  simpa [AuxStruct54.sd] using this
end AuxNs34

end aux_sym_6671.aux_sym_9538
