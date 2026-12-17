import Proofs.Matrix.MatrixSubmoduleComplex12
import Proofs.MvPolynomial.MvpolyComplexFinset11

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.B
open aux_sym_6671 hiding aux_sym_1032
open AuxNs1671 AuxNs1671.AuxNs6218 AuxNs5875.aux_sym_6742 Function
open aux_sym_9078.F (aux_sym_4243)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable (a : AuxStruct182) (y : AuxStruct44) (fx : aux_sym_3620.aux_sym_4831)
include a y fx

theorem aux_lem_5713 : auxDef_11561 := fun t l1 aux_sym_6869 aux_sym_8248 g r j B B' e aux_sym_9551 M M' κ κ' _ _ θ θ' aux_sym_3308 L L' => by
  obtain ⟨aux_sym_8407, aux_sym_6691, ⟨k, aux_sym_5404⟩, aux_sym_9087, aux_sym_7089⟩ := aux_sym_6869 g r j B B' e aux_sym_9551
  obtain ⟨T1, aux_sym_1183⟩ := aux_sym_8248 g r j B B' e aux_sym_9551 M M' κ κ' θ θ' aux_sym_3308 L L'
  obtain ⟨𝒯, aux_sym_1403⟩ := L.mod
  obtain ⟨h_step_53088, aux_sym_6072⟩ := L'.mod
  obtain ⟨h_step_49226, aux_sym_4182⟩ := aux_lem_30084 aux_sym_1403 j
  have h_step_27377 := (a.G.f.fld_1818 _ _ _ _ _ aux_sym_6072).1
  have aux_sym_9867 := (a.G.f.fld_1818 _ _ _ _ _ aux_sym_4182).1
  have N := a.G.f.fld_1254 _ _ _ (a.G.f.fld_1818 _ _ _ _ _ aux_sym_1403).1
  have N' := a.G.f.fld_1254 _ _ _ h_step_27377
  have h_step_24899 := a.G.f.fld_1254 _ _ _ aux_sym_9867
  have d0 : ∀ {W p}, aux_sym_3452 e p ∈ B'.X _ → aux_sym_3452 e p ∈ W → p ∈ aux_sym_9054 (r := r) e M W := fun m h => ⟨_, fun i => ⟨(aux_sym_6691 _).1 m i, aux_mem_lem_2483 rfl⟩, h⟩
  have d1 : ∀ {W W'}, W ⊆ W' → aux_sym_9054 (r := r) e M W ⊆ aux_sym_9054 e M W' := fun s _ ⟨p, u, v⟩ => ⟨p, u, s v⟩
  have aux_sym_768 : aux_sym_3452 e '' aux_sym_861 j (B.X r) ⊆ B'.X _ := by rintro _ ⟨p, h, rfl⟩; exact (aux_sym_6691 p).2 fun i => h i trivial
  have d2 : ∀ {W}, W ⊆ aux_sym_3452 e '' aux_sym_861 j (B.X r) → aux_sym_9054 e M (aux_sym_1032 M' W) = aux_sym_9054 e M W := fun s => Set.Subset.antisymm (by
    rintro q ⟨p, u, v⟩
    obtain ⟨_, w, -, v⟩ := aux_mem_lem_1600 a (s.trans aux_sym_768) v
    obtain ⟨p₀, m, rfl⟩ := s w
    obtain ⟨c1, c2⟩ := aux_eq_zero_lem_1507 a l1 L' (aux_sym_768 ⟨_, m, rfl⟩)
    obtain ⟨aux_sym_10146, aux_sym_10046⟩ := aux_sym_1183 _ (aux_subset_lem_64 (Set.singleton_subset_iff.2 ⟨_, m, rfl⟩)) c1
    have : aux_sym_9054 e M (aux_sym_1032 M' {aux_sym_3452 e p₀}) ⊆ Set.univ.pi fun i => aux_sym_1032 M {p₀ i} := by_contra fun h => Nat.not_lt_zero _
      (((h_step_24899.2.2.2.2 _ (aux_lem_18387 aux_sym_1403 fun i => (aux_eq_zero_lem_1507 a l1 L (m i trivial)).1)).2 _ aux_sym_10146
        ⟨fun q h => ⟨p₀, fun i => ⟨m i trivial, h i trivial⟩, aux_mem_lem_2483 rfl⟩, h⟩).trans_eq (aux_sym_10046.trans c2))
    exact ⟨p₀, fun i => ⟨m i trivial, this ⟨p, u, v⟩ i trivial⟩, w⟩) (d1 fun _ => aux_mem_lem_2483)
  have aux_sym_9191 : ∀ {l p}, aux_sym_7570 l (aux_sym_3452 e p) → aux_sym_179 l (aux_sym_3452 e p) ⊆ Set.range (aux_sym_3452 e) → aux_sym_179 l (aux_sym_3452 e p) ⊆ aux_sym_3452 e '' aux_sym_861 j (B.X r) := fun o s z u => by
    obtain ⟨q, rfl⟩ := s u
    exact ⟨q, fun i _ => (aux_sym_6691 q).1 ((aux_sym_3220 l1 o).2.2.1 u) i, rfl⟩
  have aux_sym_8367 : ∀ {l p}, aux_sym_7570 l (aux_sym_3452 e p) → aux_sym_179 l (aux_sym_3452 e p) ⊆ Set.range (aux_sym_3452 e) →
      aux_sym_9078.F.auxDef_14139 (aux_sym_861 j (B.X r)) (aux_sym_4243 (aux_sym_9569 (aux_sym_2838 (aux_sym_2832.co M) θ))) (aux_sym_9054 e M (aux_sym_179 l (aux_sym_3452 e p))) ∧
      aux_sym_9078.F.dim (aux_sym_861 j (B.X r)) (aux_sym_4243 (aux_sym_9569 (aux_sym_2838 (aux_sym_2832.co M) θ))) (aux_sym_9054 e M (aux_sym_179 l (aux_sym_3452 e p))) = aux_sym_5355 l (aux_sym_3452 e p) := fun o s => by
    obtain ⟨c1, c2⟩ := L'.alg _ _ (aux_sym_3220 l1 o).1
    rw [← c2, ← d2 (aux_sym_9191 o s)]
    exact aux_sym_1183 _ (aux_subset_lem_64 (aux_sym_9191 o s)) c1
  have wr : ∀ {p}, aux_sym_3452 e p ∈ B'.X _ → aux_sym_179 (aux_sym_2974 ⊥ (aux_sym_3452 e p)) (aux_sym_3452 e p) ⊆ Set.range (aux_sym_3452 (r := r) e) := fun m z u =>
    have o := (aux_sym_5404 _).2 ⟨m, _, rfl⟩
    ((aux_sym_5404 z).1 ((aux_sym_3220 l1 o).2.2.2.le (aux_subset_lem_70 a l1 o u))).2
  have aux_sym_2767 : ∀ {p}, aux_sym_3452 e p ∈ B'.X _ → IsLeast {Z | auxDef_11560 (r := r) e M Z ∧ p ∈ Z} (aux_decl_565 e M p) := fun {p} m => by
    refine ⟨⟨⟨_, p, aux_sym_2709 l1 m, wr m, rfl⟩, d0 m (aux_sym_3220 l1 (aux_sym_2709 l1 m)).2.1⟩, ?_⟩
    rintro _ ⟨⟨l, p₀, o, s, rfl⟩, p₁, u, v⟩ q ⟨q₁, u', v'⟩
    choose γ g1 δ g2 _ aux_sym_8244 aux_sym_10718 using fun i => (u i).2
    obtain rfl : _ = p₁ := funext aux_sym_8244
    obtain rfl := funext aux_sym_10718
    obtain ⟨γ', c1, c2⟩ := matrix_eq_lem_155 a j γ fun i => aux_sym_2832.aux_sym_9218 a.l (g1 i)
    obtain ⟨δ', aux_sym_10146, aux_sym_10046⟩ := aux_eq_lem_16249 y.lv _ j _ e aux_sym_9551 δ fun i => aux_sym_10111 y.lv _ L.aux_sym_5807.2.1 (g2 i)
    have c : ∀ x, (∀ i, x i ∈ B.X r) → aux_sym_192 γ' δ' (aux_sym_3452 e x) = aux_sym_3452 e fun i => aux_sym_192 (γ i) (δ i) (x i) := fun x h =>
      Prod.ext (c2 _ fun i => (h i).1) (aux_sym_10046 fun i => (x i).2)
    obtain ⟨-, -, aux_sym_7779, eA⟩ := aux_sym_3220 l1 o
    have aux_sym_4544 := (aux_eq_lem_825 t l1 aux_sym_4960 c1 aux_sym_10146 (aux_sym_7779 v)).2.1
    rw [c _ fun i => (u i).1] at aux_sym_4544
    obtain ⟨w, aux_sym_3055, aux_sym_2416⟩ := aux_sym_4544.ge v'
    have aux_sym_9490 := eA.ge ((aux_sym_3220 l1 (eA.le v)).2.2.2.le (aux_subset_lem_70 a l1 (eA.le v) aux_sym_3055))
    obtain ⟨x, hx, rfl⟩ := aux_sym_9191 o s aux_sym_9490
    obtain rfl := aux_sym_8407 ((c x fun i => hx i trivial).symm.trans aux_sym_2416)
    exact ⟨x, fun i => ⟨hx i trivial, aux_mem_lem_2618 a (Set.singleton_subset_iff.2 (hx i trivial)) ⟨_, g1 i, _, g2 i, _, rfl, rfl⟩ (u' i).2⟩, aux_sym_9490⟩
  have d3 : ∀ {Z}, aux_sym_9078.F.aux_sym_223 (aux_sym_861 j (B.X r)) (aux_sym_4243 (aux_sym_9569 (aux_sym_2838 (aux_sym_2832.co M) θ))) Z → aux_sym_9054 e M (aux_sym_1032 M' (aux_sym_3452 e '' Z)) ⊆ Z := fun c => by
    rw [d2 (Set.image_mono (aux_sym_2832.aux_sym_220.aux_sym_840 c))]
    rintro q ⟨_, u, p, v, w⟩
    obtain rfl := aux_sym_8407 w
    have m := fun i => aux_lem_11651 a l1 L (u i).1 (u i).2
    exact aux_mem_lem_939 c (fun i _ => m i) v fun i => (L.sep _ (m i) _ (u i).1).2 (aux_mem_lem_717 a (u i).1 (u i).2)
  have aux_sym_3724 : ∀ {W}, W ⊆ aux_sym_1032 M' (aux_sym_3452 e '' aux_sym_861 j (B.X r)) → aux_sym_9078.F.auxDef_14139 (B'.X _) (aux_sym_4243 (aux_sym_2838 (aux_sym_2832.co M') θ')) W →
      aux_sym_9078.F.aux_sym_3781 (aux_sym_861 j (B.X r)) (aux_sym_4243 (aux_sym_9569 (aux_sym_2838 (aux_sym_2832.co M) θ))) (auxDef_11560 e M) (aux_sym_9054 e M W) =
        aux_sym_9078.F.aux_sym_3781 (B'.X _) (aux_sym_4243 (aux_sym_2838 (aux_sym_2832.co M') θ')) (aux_sym_1043 M' ⊥) W := fun {W} s c => by
    obtain ⟨_, ⟨⟨p, m, rfl⟩, u⟩, v⟩ := aux_mem_lem_1958 a l1 L' (P := aux_sym_3452 e '' aux_sym_861 j (B.X r) ∩ W) c (Set.inter_subset_left.trans aux_sym_768) fun w h => by
      obtain ⟨z, u, v, v'⟩ := aux_mem_lem_1600 a aux_sym_768 (s h)
      exact aux_subset_lem_64 (Set.singleton_subset_iff.2 (Set.mem_inter u (aux_decl_279 a l1 L' c.1 h v))) v'
    have m := aux_sym_768 ⟨p, m, rfl⟩
    have o := aux_sym_2709 l1 m
    have q := aux_mem_lem_836 a y t l1 L' m
    rw [aux_eq_lem_8918 a.G.f.fld_1254 h_step_27377 ⟨⟨q.1.1, v⟩, fun Z h => q.2 ⟨h.1, h.2 u⟩⟩, aux_eq_lem_8918 a.G.f.fld_1254 aux_sym_9867 (Z := aux_decl_565 e M p)
      ⟨⟨(aux_sym_2767 m).1.1, (d1 v).trans (d2 (aux_sym_9191 o (wr m))).le⟩, fun Z h => (aux_sym_2767 m).2 ⟨h.1, h.2 (d0 m u)⟩⟩]
    exact congrArg₂ (fun u v : ℕ => (u : ℤ) - v) ((aux_sym_8367 o (wr m)).2.trans (L'.alg _ _ (aux_sym_3220 l1 o).1).2.symm) (aux_sym_1183 W s c).2
  refine ⟨⟨?_, ⟨?_, fun p m => aux_sym_2767 (aux_sym_768 ⟨p, m, rfl⟩)⟩, ?_, ?_⟩, fun Z W c ⟨aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ => ?_⟩
  · rintro _ ⟨l, p, o, s, rfl⟩
    exact (aux_sym_8367 o s).1
  · have := aux_lem_32782 (B := B') (r := r * j)
    refine (Set.countable_range fun l : B'.L (r * j) => aux_sym_9054 e M {z | aux_sym_7570 l z}).mono ?_
    rintro _ ⟨l, p, o, -, rfl⟩
    exact ⟨l, congrArg _ (aux_sym_3220 l1 o).2.2.2.symm⟩
  · rintro _ Z p ⟨l, x, n, -, rfl⟩ h T lt -
    obtain ⟨-, aux_sym_7779, f, -⟩ := ((l1 g r B).2 l x).2 n
    obtain ⟨c1, c2⟩ := L.alg _ _ n
    obtain ⟨z, aux_sym_7014, aux_sym_619⟩ := aux_mem_lem_1958 a l1 L c1 aux_sym_7779 subset_rfl
    choose q aux_sym_1323 aux_sym_1492 aux_sym_4257 using fun i => aux_mem_lem_1600 a aux_sym_7779 (h i).2.1
    have m := (aux_sym_6691 q).2 fun i => aux_sym_7779 (aux_sym_1323 i)
    have aux_sym_4711 := fun z h => (L.alg _ z (aux_sym_3220 l1 (aux_sym_2709 l1 h)).1).2
    refine ⟨q, fun i => ⟨aux_sym_7779 (aux_sym_1323 i), (L.sep _ (aux_sym_2832.aux_sym_220.aux_sym_840 c1.1 (h i).2.1) _ (aux_sym_7779 (aux_sym_1323 i))).2 (aux_sym_1492 i)⟩,
      (Nat.cast_le.2 ((aux_sym_8367 (aux_sym_2709 l1 m) (wr m)).2.le.trans (aux_sym_7089 l x q n aux_sym_1323))).trans ?_⟩
    rw [Nat.cast_add, Nat.cast_sum]
    refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
    obtain ⟨n', e1, e2, -⟩ := f _ (aux_sym_1323 i)
    have aux_sym_7858 := ((((l1 g r B).2 l _).2 n').2.2.1 z (e1.ge aux_sym_7014)).2.2.2 ⊥ (aux_lem_286 _)
    have aux_sym_755 := (N.2.2.2.1 _ _ (lt.2 ⟨(aux_mem_lem_836 a y t l1 L (aux_sym_7779 aux_sym_7014)).1.1, aux_sym_619⟩)).trans (aux_sym_4711 z (aux_sym_7779 aux_sym_7014)).le
    have aux_sym_6595 := (aux_sym_4711 _ (aux_sym_7779 (aux_sym_1323 i))).ge.trans (N.2.2.2.1 _ _ ((aux_mem_lem_836 a y t l1 L (aux_sym_7779 (aux_sym_1323 i))).2 ⟨(h i).1, by
      obtain ⟨⟨l', x', o, -, e⟩, -, u⟩ := h i
      exact aux_decl_279 a l1 L (e ▸ (L.alg _ _ (aux_sym_3220 l1 o).1).1.1) u (aux_sym_1492 i)⟩))
    omega
  · intro V Y p c lt h s
    have aux_sym_5312 : ∀ Y, aux_sym_10315 M ⊥ Y → aux_sym_9078.F.auxDef_14139 (B.X r) (aux_sym_4243 (aux_sym_2838 (aux_sym_2832.co M) θ)) Y := by
      rintro _ ⟨l, x, n, -, rfl⟩
      exact (L.alg _ _ n).1
    have aux_sym_4298 := aux_sym_2832.aux_sym_220.aux_sym_840 (aux_sym_5312 Y lt.1.1).1
    obtain ⟨n, -, aux_sym_7779, -⟩ := aux_sym_3220 l1 (aux_sym_2709 l1 ((aux_sym_6691 p).2 fun i => aux_sym_4298 (lt.1.2 (h i))))
    have key : ∀ τ : Finset (Fin j), ∀ q, (∀ i, q i ∈ Y) → (∀ i ∉ τ, q i ∈ V) → q ∈ aux_decl_565 e M p := fun τ => by
      induction τ using Finset.induction_on with
      | empty => exact fun q _ u => s fun i _ => u i (Finset.notMem_empty i)
      | insert i τ _ ih =>
        intro q u v
        let F := fun x : Fin j → B.P r => {z | aux_sym_3452 e (update x i z) ∈ aux_sym_179 (aux_sym_2974 ⊥ (aux_sym_3452 e p)) (aux_sym_3452 e p)}
        have aux_sym_7538 : ∀ x, (F x).Nonempty → aux_sym_10315 M ⊥ (aux_sym_1032 M (F x)) := fun x ⟨z, m⟩ => by
          obtain ⟨n', e1, -⟩ := (((l1 _ _ B').2 _ _).2 n).2.2.1 _ m
          obtain ⟨k, aux_sym_5336, aux_sym_5555⟩ := aux_sym_9087 _ _ i n'
          refine ⟨k, _, aux_sym_5336, aux_lem_286 _, congrArg _ ?_⟩
          simp only [aux_sym_5555, e1, update_idem, F]
        obtain ⟨_, ⟨x, ⟨x1, aux_sym_9368⟩, rfl⟩, c'⟩ := aux_sym_122.of_complex_lem_625 a.G.f.fld_1557 aux_sym_1403 c (((Set.countable_univ_pi fun k => aux_lem_1924 (M := M) (q k)).mono
          (Set.inter_subset_left (t := {x | (F x).Nonempty}))).image fun x => aux_sym_1032 M (F x))
          (by rintro _ ⟨x, h, rfl⟩; exact (aux_sym_5312 _ (aux_sym_7538 x h.2)).1) fun z m => by
            obtain ⟨x, x1, aux_sym_9368⟩ := ih (update q i z) ((forall_update_iff q fun _ z => z ∈ Y).2 ⟨lt.1.2 m, fun k _ => u k⟩)
              ((forall_update_iff q fun k z => k ∉ τ → z ∈ V).2 ⟨fun _ => m, fun k h h' => v k (by simp [h, h'])⟩)
            have aux_sym_9616 : x i ∈ F (update x i (q i)) := by simpa only [F, Set.mem_setOf_eq, update_idem, update_eq_self] using aux_sym_9368
            refine ⟨_, ⟨update x i (q i), ⟨fun k _ => (forall_update_iff x fun k z => z ∈ aux_sym_1032 M {q k}).2 ⟨aux_mem_lem_2483 rfl, fun k h => ?_⟩ k,
              _, aux_sym_9616⟩, rfl⟩, aux_subset_lem_64 (Set.singleton_subset_iff.2 aux_sym_9616) (update_self i z q ▸ (x1 i).2)⟩
            exact aux_mem_lem_717 a (x1 k).1 (update_of_ne h z q ▸ (x1 k).2)
        obtain ⟨γ, g1, δ, g2, z, m, e1⟩ := lt.2 ⟨aux_sym_7538 x aux_sym_9368, c'⟩ (u i)
        exact ⟨update x i z, fun k => ⟨(aux_sym_6691 _).1 (aux_sym_7779 m) k, (forall_update_iff x fun k z => q k ∈ aux_sym_1032 M {z}).2
          ⟨⟨γ, g1, δ, g2, z, rfl, e1⟩, fun k _ => aux_mem_lem_717 a (aux_sym_4298 (u k)) (x1 k trivial)⟩ k⟩, m⟩
    exact (sum_le_lem_202 aux_sym_1403 fx _ (fun _ => Y) (fun _ => aux_sym_5312 Y lt.1.1) (by simp)).trans (h_step_24899.2.2.2.1 _ _ fun q u =>
      key Finset.univ q (fun i => u i trivial) fun i v => absurd (Finset.mem_univ i) v)
  · obtain ⟨f1, f2⟩ := N'.2.1 _ (T1 W aux_sym_3055.1)
    have h_step_29963 := aux_subset_lem_64 (M := M') (Set.image_mono (f := aux_sym_3452 e) (aux_sym_2832.aux_sym_220.aux_sym_840 c))
    have h_step_3653 := aux_subset_lem_64 (M := M') (Set.image_mono (f := aux_sym_3452 e) aux_sym_2416)
    obtain ⟨_, ⟨W', ⟨⟨u1, aux_sym_8753⟩, -⟩, rfl⟩, aux_sym_10939⟩ := (h_step_24899.2.2.1 _ (f1.image (aux_sym_9054 e M)) (by
      rintro _ ⟨W', u, rfl⟩
      exact (aux_sym_1183 W' (u.1.2.trans (h_step_3653.trans h_step_29963)) u.1.1).1.1)).2 W aux_sym_3055 fun p m => by
        obtain ⟨W', u, v⟩ := f2.le (aux_mem_lem_2483 ⟨p, m, rfl⟩)
        exact ⟨_, ⟨W', u, rfl⟩, d0 (aux_sym_2832.aux_sym_220.aux_sym_840 u.1.1.1 v) v⟩
    obtain rfl := aux_sym_10939.antisymm ((d1 aux_sym_8753).trans (d3 aux_sym_3055.1))
    refine ⟨W', ⟨u1, aux_sym_8753.trans h_step_3653, fun W'' v1 v2 v3 => ?_⟩, rfl⟩
    obtain ⟨aux_sym_5719, aux_sym_3314⟩ := aux_sym_1183 W'' (v3.trans h_step_29963) v1
    rw [← aux_sym_3724 (v3.trans h_step_29963) v1, ← aux_sym_3724 (aux_sym_8753.trans (h_step_3653.trans h_step_29963)) u1]
    refine aux_sym_9490 _ aux_sym_5719 ⟨d1 v2.1, fun h => ?_⟩ ((d1 v3).trans (d3 c))
    exact absurd ((N'.2.2.2.2 _ u1).2 _ v1 v2) (not_lt.2 (aux_sym_3314.ge.trans ((h_step_24899.2.2.2.1 _ _ h).trans (aux_sym_1183 W' (aux_sym_8753.trans (h_step_3653.trans h_step_29963)) u1).2.le)))
end AuxNs5875.B
