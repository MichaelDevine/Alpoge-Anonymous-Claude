import Proofs.Matrix.MatrixDetSubgroup7

set_option autoImplicit false
namespace AuxNs383.AuxNs3175
open AuxNs383.AuxNs4960 Set

theorem aux_lem_4947 (n1 : aux_sym_9078.F.aux_sym_10678) : AuxNs3175 := by
  intro A X S D 𝓕 aux_sym_1043 hN hS0 hS hD h
  obtain ⟨aux_sym_7635, -, -, aux_sym_6145, -⟩ := n1 A X 𝓕 hN
  have cS : aux_sym_223 X 𝓕 S := (hS0.1 S hS).1
  have h_step_5170 : D ⊆ X := fun x hx => cS.elim fun T u => (u.2.subset (hD hx)).1
  have aux_sym_9054 : ∀ Z, aux_sym_223 X 𝓕 Z → aux_sym_223 D 𝓕 (Z ∩ D) := fun Z ⟨T, t, e⟩ =>
    ⟨T, t, Set.ext fun x => ⟨fun u => ⟨u.2, (e.subset u.1).2⟩, fun u => ⟨e.superset ⟨h_step_5170 u.1, u.2⟩, u.1⟩⟩⟩
  have up : ∀ Y, aux_sym_223 D 𝓕 Y → ∃ Z, aux_sym_223 X 𝓕 Z ∧ Z ⊆ S ∧ Z ∩ D = Y := fun Y ⟨T, t, e⟩ =>
    ⟨{p ∈ X | ∀ f ∈ T, f p = 0} ∩ S, aux_sym_7635 _ _ ⟨T, t, rfl⟩ cS, inter_subset_right, Set.ext fun x =>
      ⟨fun u => e.superset ⟨u.2, u.1.1.2⟩, fun u => ⟨⟨⟨h_step_5170 (e.subset u).1, (e.subset u).2⟩, hD (e.subset u).1⟩, (e.subset u).1⟩⟩⟩
  have le : ∀ {Z Z'}, aux_sym_223 X 𝓕 Z → aux_sym_223 X 𝓕 Z' → Z ⊆ S → (Z ∩ D ⊆ Z' ∩ D ↔ Z ⊆ Z') := fun a b c =>
    ⟨fun u => h _ _ a b c (u.trans inter_subset_left), fun u => inter_subset_inter_left _ u⟩
  have lt : ∀ {Z Z'}, aux_sym_223 X 𝓕 Z → aux_sym_223 X 𝓕 Z' → Z ⊆ S → Z' ⊆ S → (Z ∩ D ⊂ Z' ∩ D ↔ Z ⊂ Z') := fun a b c d =>
    and_congr (le a b c) (not_congr (le b a d))
  have s1 : ∀ W, auxDef_14139 X 𝓕 W → W ⊆ S → auxDef_14139 D 𝓕 (W ∩ D) := fun W w c =>
    ⟨aux_sym_9054 W w.1, by_contra fun u => w.2.1.elim fun x hx => h W ∅ w.1 hN.empty c (not_nonempty_iff_eq_empty.1 u).subset hx,
      fun Y Z y z u => by
        obtain ⟨Y, aux_sym_2778, -, rfl⟩ := up Y y
        obtain ⟨Z, aux_sym_7014, -, rfl⟩ := up Z z
        exact (w.2.2 Y Z aux_sym_2778 aux_sym_7014 (h W _ w.1 (hN.union _ _ aux_sym_2778 aux_sym_7014) c
          (u.trans (union_subset_union inter_subset_left inter_subset_left)))).imp
            (inter_subset_inter_left _) (inter_subset_inter_left _)⟩
  have s2 : ∀ Y, auxDef_14139 D 𝓕 Y → ∃ W, auxDef_14139 X 𝓕 W ∧ W ⊆ S ∧ W ∩ D = Y := fun Y y => by
    obtain ⟨W, w, c, rfl⟩ := up Y y.1
    exact ⟨W, ⟨w, y.2.1.mono inter_subset_left, fun Y Z a b u => (y.2.2 _ _ (aux_sym_9054 Y a) (aux_sym_9054 Z b) fun x hx =>
      (u hx.1).imp (fun v => ⟨v, hx.2⟩) fun v => ⟨v, hx.2⟩).imp (le w a c).1 (le w b c).1⟩, c, rfl⟩
  have ch : ∀ Z, aux_sym_223 X 𝓕 Z → Z ⊆ S → aux_decl_20 D 𝓕 (Z ∩ D) = aux_decl_20 X 𝓕 Z := fun Z z c => Set.ext fun n =>
    ⟨fun ⟨k, aux_sym_5336, aux_sym_5555⟩ => by
      choose W aux_sym_3055 aux_sym_2416 aux_sym_9490 using fun i => s2 _ (aux_sym_5555 i).1
      exact ⟨W, fun i i' u => (lt (aux_sym_3055 i).1 (aux_sym_3055 i').1 (aux_sym_2416 i) (aux_sym_2416 i')).1 (by rw [aux_sym_9490, aux_sym_9490]; exact aux_sym_5336 u),
        fun i => ⟨aux_sym_3055 i, (le (aux_sym_3055 i).1 z (aux_sym_2416 i)).1 (by rw [aux_sym_9490]; exact (aux_sym_5555 i).2)⟩⟩,
    fun ⟨k, aux_sym_5336, aux_sym_5555⟩ => ⟨fun i => k i ∩ D, fun i i' u => (lt (aux_sym_5555 i).1.1 (aux_sym_5555 i').1.1 ((aux_sym_5555 i).2.trans c)
      ((aux_sym_5555 i').2.trans c)).2 (aux_sym_5336 u), fun i => ⟨s1 _ (aux_sym_5555 i).1 ((aux_sym_5555 i).2.trans c), inter_subset_inter_left _ (aux_sym_5555 i).2⟩⟩⟩
  have aux_sym_3558 : ∀ Z, aux_sym_223 X 𝓕 Z → Z ⊆ S → dim D 𝓕 (Z ∩ D) = dim X 𝓕 Z := fun Z z c => congrArg sSup (ch Z z c)
  have aux_sym_3724 : ∀ W, auxDef_14139 X 𝓕 W → W ⊆ S →
      aux_sym_3781 D 𝓕 (fun Y => ∃ T, aux_sym_1043 T ∧ T ⊆ S ∧ Y = T ∩ D) (W ∩ D) = aux_sym_3781 X 𝓕 aux_sym_1043 W := fun W w c => by
    obtain ⟨T, ⟨t1, t2⟩, aux_sym_9222⟩ := hS0.2 W w
    have aux_sym_569 : T ⊆ S := aux_sym_9222 ⟨hS, c⟩
    have a : IsLeast {n | ∃ Y, (∃ T, aux_sym_1043 T ∧ T ⊆ S ∧ Y = T ∩ D) ∧ W ∩ D ⊆ Y ∧ dim D 𝓕 Y = n} (dim X 𝓕 T) :=
      ⟨⟨_, ⟨T, t1, aux_sym_569, rfl⟩, inter_subset_inter_left _ t2, aux_sym_3558 T (hS0.1 T t1).1 aux_sym_569⟩, by
        rintro _ ⟨_, ⟨T', u1, aux_sym_8753, rfl⟩, aux_sym_10939, rfl⟩
        rw [aux_sym_3558 T' (hS0.1 T' u1).1 aux_sym_8753]
        exact aux_sym_6145 _ _ (aux_sym_9222 ⟨u1, (le w.1 (hS0.1 T' u1).1 c).1 aux_sym_10939⟩)⟩
    have b : IsLeast {n | ∃ T, aux_sym_1043 T ∧ W ⊆ T ∧ dim X 𝓕 T = n} (dim X 𝓕 T) :=
      ⟨⟨T, t1, t2, rfl⟩, by rintro _ ⟨T', u1, aux_sym_8753, rfl⟩; exact aux_sym_6145 _ _ (aux_sym_9222 ⟨u1, aux_sym_8753⟩)⟩
    unfold aux_sym_3781
    rw [a.csInf_eq, b.csInf_eq, aux_sym_3558 W w.1 c]
  have aux_sym_10316 : aux_decl_20 D 𝓕 D = aux_decl_20 X 𝓕 S := (congrArg _ (inter_eq_right.2 hD).symm).trans (ch S cS subset_rfl)
  refine ⟨⟨empty_inter D ▸ aux_sym_9054 ∅ hN.empty, fun Y Z y z => ?_, fun 𝒞 ⟨Y, hY⟩ c => ?_, ?_⟩, s1, aux_sym_10316, ⟨?_, fun Y y => ?_⟩,
    fun o V v => ?_⟩
  · obtain ⟨Y, aux_sym_2778, -, rfl⟩ := up Y y
    obtain ⟨Z, aux_sym_7014, -, rfl⟩ := up Z z
    rw [← union_inter_distrib_right]
    exact aux_sym_9054 _ (hN.union _ _ aux_sym_2778 aux_sym_7014)
  · obtain ⟨Z, ⟨aux_sym_7014, aux_sym_619, aux_sym_2634⟩, m⟩ := hN.wf {Z | aux_sym_223 X 𝓕 Z ∧ Z ⊆ S ∧ Z ∩ D ∈ 𝒞}
      ((up Y (c Y hY)).elim fun Z u => ⟨Z, u.1, u.2.1, by rw [u.2.2]; exact hY⟩) fun _ u => u.1
    refine ⟨Z ∩ D, aux_sym_2634, fun Y' y u => ?_⟩
    obtain ⟨Z', a, b, rfl⟩ := up Y' (c Y' y)
    exact inter_subset_inter_left _ (m ⟨a, b, y⟩ ((le a aux_sym_7014 b).1 u))
  · show BddAbove (aux_decl_20 D 𝓕 D)
    rw [aux_sym_10316]
    refine BddAbove.mono (t := aux_decl_20 X 𝓕 X) ?_ hN.bdd
    rintro n ⟨k, aux_sym_5336, aux_sym_5555⟩
    exact ⟨k, aux_sym_5336, fun i => ⟨(aux_sym_5555 i).1, (aux_sym_5555 i).2.trans fun x hx => cS.elim fun T u => (u.2.subset hx).1⟩⟩
  · rintro _ ⟨T, t1, t2, rfl⟩
    exact s1 T (hS0.1 T t1) t2
  · obtain ⟨W, w, c, rfl⟩ := s2 Y y
    obtain ⟨T, ⟨t1, t2⟩, aux_sym_9222⟩ := hS0.2 W w
    refine ⟨T ∩ D, ⟨⟨T, t1, aux_sym_9222 ⟨hS, c⟩, rfl⟩, inter_subset_inter_left _ t2⟩, ?_⟩
    rintro _ ⟨⟨T', u1, aux_sym_8753, rfl⟩, aux_sym_10939⟩
    exact inter_subset_inter_left _ (aux_sym_9222 ⟨u1, (le w.1 (hS0.1 T' u1).1 c).1 aux_sym_10939⟩)
  · obtain ⟨V, v1, v2, rfl⟩ := s2 V v
    refine ((o V v1).image (· ∩ D)).subset fun Y y => ?_
    obtain ⟨W, w, c, rfl⟩ := s2 Y y.1
    refine ⟨W, ⟨w, (le w.1 v1.1 c).1 y.2.1, fun W' w' u u' => ?_⟩, rfl⟩
    rw [← aux_sym_3724 W w c, ← aux_sym_3724 W' w' (u'.trans v2)]
    exact y.2.2 _ (s1 W' w' (u'.trans v2)) ((lt w.1 w'.1 c (u'.trans v2)).2 u) (inter_subset_inter_left _ u')

end AuxNs383.AuxNs3175
