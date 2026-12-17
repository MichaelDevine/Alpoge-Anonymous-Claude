import Mathlib
import Proofs.Finset.FinsetCardSum87
import Proofs.Finset.FinsetEq14

namespace AuxNs288

namespace AuxNs3766

namespace AuxNs3193

variable {A : Type*} [AddCommGroup A]

private structure aux_sym_190 (X Y Z : Type*) [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] where
  f : X →+ Y
  g : Y →+ Z
  hf : Function.Injective f
  hg : Function.Surjective g
  hfg : Function.Exact f g
  aux_sym_3450 : X →+ X
  aux_sym_3342 : X →+ X
  PB : Y →+ Y
  aux_sym_7717 : Y →+ Y
  aux_sym_5976 : Z →+ Z
  aux_sym_3882 : Z →+ Z
  aux_sym_6520 : ∀ a, f (aux_sym_3450 a) = PB (f a)
  aux_sym_3294 : ∀ a, f (aux_sym_3342 a) = aux_sym_7717 (f a)
  aux_sym_10767 : ∀ b, g (PB b) = aux_sym_5976 (g b)
  aux_sym_883 : ∀ b, g (aux_sym_7717 b) = aux_sym_3882 (g b)
  fld_859 : ∀ b, PB (aux_sym_7717 b) = 0
  fld_2343 : ∀ b, aux_sym_7717 (PB b) = 0

namespace aux_sym_190

private def swap {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : aux_sym_190 X Y Z) : aux_sym_190 X Y Z where
  f := K.f
  g := K.g
  hf := K.hf
  hg := K.hg
  hfg := K.hfg
  aux_sym_3450 := K.aux_sym_3342
  aux_sym_3342 := K.aux_sym_3450
  PB := K.aux_sym_7717
  aux_sym_7717 := K.PB
  aux_sym_5976 := K.aux_sym_3882
  aux_sym_3882 := K.aux_sym_5976
  aux_sym_6520 := K.aux_sym_3294
  aux_sym_3294 := K.aux_sym_6520
  aux_sym_10767 := K.aux_sym_883
  aux_sym_883 := K.aux_sym_10767
  fld_859 := K.fld_2343
  fld_2343 := K.fld_859

private def auxDef_2476 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : aux_sym_190 X Y Z) : K.aux_sym_3450.ker →+ K.PB.ker :=
  AddMonoidHom.mk' (fun x => ⟨K.f (x : X), by
    rw [AddMonoidHom.mem_ker, ← K.aux_sym_6520, AddMonoidHom.mem_ker.mp x.2, map_zero]⟩)
    (fun x y => Subtype.ext (map_add K.f (x : X) y))

private def auxDef_11328 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : aux_sym_190 X Y Z) : K.PB.ker →+ K.aux_sym_5976.ker :=
  AddMonoidHom.mk' (fun x => ⟨K.g (x : Y), by
    rw [AddMonoidHom.mem_ker, ← K.aux_sym_10767, AddMonoidHom.mem_ker.mp x.2, map_zero]⟩)
    (fun x y => Subtype.ext (map_add K.g (x : Y) y))

private def aux_decl_667 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : aux_sym_190 X Y Z) :
    (K.aux_sym_3450.ker ⧸ K.aux_sym_3342.range.addSubgroupOf K.aux_sym_3450.ker) →+
      (K.PB.ker ⧸ K.aux_sym_7717.range.addSubgroupOf K.PB.ker) :=
  QuotientAddGroup.map _ _ K.auxDef_2476 (by
    intro x hx
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf]
    rw [AddSubgroup.mem_addSubgroupOf] at hx
    obtain ⟨a, ha⟩ := hx
    exact ⟨K.f a, by rw [← K.aux_sym_3294, ha]; rfl⟩)

private def aux_decl_900 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : aux_sym_190 X Y Z) :
    (K.PB.ker ⧸ K.aux_sym_7717.range.addSubgroupOf K.PB.ker) →+
      (K.aux_sym_5976.ker ⧸ K.aux_sym_3882.range.addSubgroupOf K.aux_sym_5976.ker) :=
  QuotientAddGroup.map _ _ K.auxDef_11328 (by
    intro x hx
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf]
    rw [AddSubgroup.mem_addSubgroupOf] at hx
    obtain ⟨a, ha⟩ := hx
    exact ⟨K.g a, by rw [← K.aux_sym_883, ha]; rfl⟩)

private theorem aux_lem_477 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : aux_sym_190 X Y Z) (c : K.aux_sym_5976.ker) :
    ∃ p : X × Y, K.g p.2 = c ∧ K.f p.1 = K.PB p.2 := by
  obtain ⟨b, hb⟩ := K.hg c
  have h0 : K.g (K.PB b) = 0 := by rw [K.aux_sym_10767, hb, AddMonoidHom.mem_ker.mp c.2]
  obtain ⟨a, ha⟩ := (K.hfg (K.PB b)).mp h0
  exact ⟨(a, b), hb, ha⟩

private theorem aux_mem_lem_1519 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : aux_sym_190 X Y Z) (a : X) (b : Y) (h : K.f a = K.PB b) :
    a ∈ K.aux_sym_3342.ker := by
  rw [AddMonoidHom.mem_ker]
  apply K.hf
  rw [K.aux_sym_3294, h, K.fld_2343, map_zero]

private theorem aux_mem_lem_1299 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : aux_sym_190 X Y Z) (a a' : X) (b b' : Y) (hb : K.g b = K.g b')
    (ha : K.f a = K.PB b) (ha' : K.f a' = K.PB b') : a - a' ∈ K.aux_sym_3450.range := by
  have h0 : K.g (b - b') = 0 := by rw [map_sub, hb, sub_self]
  obtain ⟨x, hx⟩ := (K.hfg (b - b')).mp h0
  refine ⟨x, K.hf ?_⟩
  rw [K.aux_sym_6520, hx, map_sub, map_sub, ha, ha']

private noncomputable def auxDef_278 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : aux_sym_190 X Y Z) (c : K.aux_sym_5976.ker) :
    K.aux_sym_3342.ker ⧸ K.aux_sym_3450.range.addSubgroupOf K.aux_sym_3342.ker :=
  QuotientAddGroup.mk ⟨(Classical.choose (K.aux_lem_477 c)).1,
    K.aux_mem_lem_1519 _ _ (Classical.choose_spec (K.aux_lem_477 c)).2⟩

private theorem aux_eq_lem_2574 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : aux_sym_190 X Y Z) (c : K.aux_sym_5976.ker) (a : X) (b : Y) (hb : K.g b = c)
    (ha : K.f a = K.PB b) :
    K.auxDef_278 c = QuotientAddGroup.mk ⟨a, K.aux_mem_lem_1519 a b ha⟩ := by
  have hs := Classical.choose_spec (K.aux_lem_477 c)
  unfold auxDef_278
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
  have := K.aux_mem_lem_1299 a _ b _ (hb.trans hs.1.symm) ha hs.2
  have e : (↑(-(⟨(Classical.choose (K.aux_lem_477 c)).1,
      K.aux_mem_lem_1519 _ _ hs.2⟩ : K.aux_sym_3342.ker) + ⟨a, K.aux_mem_lem_1519 a b ha⟩) : X) =
      a - (Classical.choose (K.aux_lem_477 c)).1 := by
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg]
    abel
  rw [e]
  exact this

private noncomputable def auxDef_4459 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : aux_sym_190 X Y Z) :
    K.aux_sym_5976.ker →+ (K.aux_sym_3342.ker ⧸ K.aux_sym_3450.range.addSubgroupOf K.aux_sym_3342.ker) :=
  AddMonoidHom.mk' K.auxDef_278 (fun c c' => by
    have h1 := Classical.choose_spec (K.aux_lem_477 c)
    have h2 := Classical.choose_spec (K.aux_lem_477 c')
    rw [K.aux_eq_lem_2574 (c + c') ((Classical.choose (K.aux_lem_477 c)).1 +
      (Classical.choose (K.aux_lem_477 c')).1)
      ((Classical.choose (K.aux_lem_477 c)).2 + (Classical.choose (K.aux_lem_477 c')).2)
      (by rw [map_add, h1.1, h2.1]; rfl) (by rw [map_add, map_add, h1.2, h2.2])]
    rfl)

private theorem aux_eq_lem_6245 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : aux_sym_190 X Y Z) (c : K.aux_sym_5976.ker) : K.auxDef_4459 c = K.auxDef_278 c := rfl

private noncomputable def delta {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : aux_sym_190 X Y Z) :
    (K.aux_sym_5976.ker ⧸ K.aux_sym_3882.range.addSubgroupOf K.aux_sym_5976.ker) →+
      (K.aux_sym_3342.ker ⧸ K.aux_sym_3450.range.addSubgroupOf K.aux_sym_3342.ker) :=
  QuotientAddGroup.lift _ K.auxDef_4459 (by
    intro c hc
    rw [AddSubgroup.mem_addSubgroupOf] at hc
    obtain ⟨c', hc'⟩ := hc
    obtain ⟨b', hb'⟩ := K.hg c'
    rw [AddMonoidHom.mem_ker, aux_eq_lem_6245,
      K.aux_eq_lem_2574 c 0 (K.aux_sym_7717 b') (by rw [K.aux_sym_883, hb', hc']) (by rw [map_zero, K.fld_859])]
    rfl)


private theorem aux_eq_lem_11236 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : aux_sym_190 X Y Z) (x : K.aux_sym_3450.ker) :
    K.aux_decl_667 (QuotientAddGroup.mk x) = QuotientAddGroup.mk (K.auxDef_2476 x) := rfl

private theorem aux_eq_lem_3709 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : aux_sym_190 X Y Z) (x : K.PB.ker) :
    K.aux_decl_900 (QuotientAddGroup.mk x) = QuotientAddGroup.mk (K.auxDef_11328 x) := rfl

private theorem aux_eq_lem_2643 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : aux_sym_190 X Y Z) (c : K.aux_sym_5976.ker) :
    K.delta (QuotientAddGroup.mk c) = K.auxDef_278 c := rfl

private theorem aux_lem_7811 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : aux_sym_190 X Y Z) : Function.Exact K.aux_decl_667 K.aux_decl_900 := by
  intro y
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
  constructor
  · intro h
    rw [aux_eq_lem_3709, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h
    obtain ⟨c', hc'⟩ := h
    have aux_sym_514 : K.aux_sym_3882 c' = K.g (x : Y) := hc'
    obtain ⟨b', hb'⟩ := K.hg c'
    have h0 : K.g ((x : Y) - K.aux_sym_7717 b') = 0 := by rw [map_sub, K.aux_sym_883, hb', aux_sym_514, sub_self]
    obtain ⟨a, ha⟩ := (K.hfg _).mp h0
    have hPa : K.aux_sym_3450 a = 0 := K.hf (by
      rw [K.aux_sym_6520, ha, map_sub, K.fld_859, AddMonoidHom.mem_ker.mp x.2, sub_zero, map_zero])
    refine ⟨QuotientAddGroup.mk ⟨a, hPa⟩, ?_⟩
    rw [aux_eq_lem_11236, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
    refine ⟨b', ?_⟩
    show K.aux_sym_7717 b' = -(K.f a) + (x : Y)
    rw [ha]
    abel
  · rintro ⟨z, hz⟩
    rw [← hz]
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [aux_eq_lem_11236, aux_eq_lem_3709, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    refine ⟨0, ?_⟩
    show K.aux_sym_3882 0 = K.g (K.f (a : X))
    rw [map_zero, (K.hfg (K.f (a : X))).mpr ⟨a, rfl⟩]

private theorem aux_lem_27249 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : aux_sym_190 X Y Z) : Function.Exact K.aux_decl_900 K.delta := by
  intro y
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective y
  have hs := Classical.choose_spec (K.aux_lem_477 c)
  constructor
  · intro h
    rw [aux_eq_lem_2643, K.aux_eq_lem_2574 c _ _ hs.1 hs.2, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf] at h
    obtain ⟨a'', ha''⟩ := h
    have aux_sym_2090 : K.aux_sym_3450 a'' = (Classical.choose (K.aux_lem_477 c)).1 := ha''
    have aux_sym_5181 : (Classical.choose (K.aux_lem_477 c)).2 - K.f a'' ∈ K.PB.ker := by
      rw [AddMonoidHom.mem_ker, map_sub, ← K.aux_sym_6520, aux_sym_2090, hs.2, sub_self]
    refine ⟨QuotientAddGroup.mk ⟨_, aux_sym_5181⟩, ?_⟩
    rw [aux_eq_lem_3709]
    congr 1
    apply Subtype.ext
    show K.g ((Classical.choose (K.aux_lem_477 c)).2 - K.f a'') = c
    rw [map_sub, hs.1, (K.hfg _).mpr ⟨a'', rfl⟩, sub_zero]
  · rintro ⟨z, hz⟩
    rw [← hz]
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [aux_eq_lem_3709, aux_eq_lem_2643,
      K.aux_eq_lem_2574 _ 0 (b : Y) rfl (by rw [map_zero, AddMonoidHom.mem_ker.mp b.2])]
    rfl

private theorem aux_lem_3754 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : aux_sym_190 X Y Z) : Function.Exact K.delta K.swap.aux_decl_667 := by
  intro y
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  constructor
  · intro h
    have h2 := (aux_eq_lem_11236 K.swap a).symm.trans h
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h2
    obtain ⟨b, hb⟩ := h2
    have hb' : K.f (a : X) = K.PB b := hb.symm
    have hc : K.g b ∈ K.aux_sym_5976.ker := by
      rw [AddMonoidHom.mem_ker, ← K.aux_sym_10767, ← hb', (K.hfg _).mpr ⟨_, rfl⟩]
    refine ⟨QuotientAddGroup.mk ⟨K.g b, hc⟩, ?_⟩
    rw [aux_eq_lem_2643, K.aux_eq_lem_2574 _ (a : X) b rfl hb']
  · rintro ⟨z, hz⟩
    rw [← hz]
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective z
    have hs := Classical.choose_spec (K.aux_lem_477 c)
    rw [aux_eq_lem_2643, K.aux_eq_lem_2574 c _ _ hs.1 hs.2]
    refine (aux_eq_lem_11236 K.swap ⟨(Classical.choose (K.aux_lem_477 c)).1,
      K.aux_mem_lem_1519 _ _ hs.2⟩).trans ?_
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    exact ⟨(Classical.choose (K.aux_lem_477 c)).2, hs.2.symm⟩

end aux_sym_190

theorem aux_exists_lem_140 {B C : Type*} [AddCommGroup B] [AddCommGroup C]
    (σA : AddMonoid.End A) (h_step_47585 : AddMonoid.End B) (h_step_37554 : AddMonoid.End C) (n : ℕ)
    (f : A →+ B) (g : B →+ C) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : Function.Exact f g) (hfσ : ∀ a, f (σA a) = h_step_47585 (f a)) (h_step_27942 : ∀ b, g (h_step_47585 b) = h_step_37554 (g b))
    (hA : σA ^ n = 1) (hB : h_step_47585 ^ n = 1) (hC : h_step_37554 ^ n = 1) :
    ∃ (f₀ : auxDef_6 σA n →+ auxDef_6 h_step_47585 n) (f₁ : auxDef_6 h_step_47585 n →+ auxDef_6 h_step_37554 n) (f₂ : auxDef_6 h_step_37554 n →+ auxDef_12638 σA n)
      (f₃ : auxDef_12638 σA n →+ auxDef_12638 h_step_47585 n) (f₄ : auxDef_12638 h_step_47585 n →+ auxDef_12638 h_step_37554 n) (f₅ : auxDef_12638 h_step_37554 n →+ auxDef_6 σA n),
      Function.Exact f₀ f₁ ∧ Function.Exact f₁ f₂ ∧ Function.Exact f₂ f₃ ∧
      Function.Exact f₃ f₄ ∧ Function.Exact f₄ f₅ ∧ Function.Exact f₅ f₀ := by
  have hpf : ∀ (i : ℕ) (a : A), f ((σA ^ i) a) = (h_step_47585 ^ i) (f a) := by
    intro i
    induction i with
    | zero => intro a; rfl
    | succ i ih =>
      intro a
      rw [pow_succ', pow_succ']
      exact (hfσ _).trans (congrArg h_step_47585 (ih a))
  have hpg : ∀ (i : ℕ) (b : B), g ((h_step_47585 ^ i) b) = (h_step_37554 ^ i) (g b) := by
    intro i
    induction i with
    | zero => intro b; rfl
    | succ i ih =>
      intro b
      rw [pow_succ', pow_succ']
      exact (h_step_27942 _).trans (congrArg h_step_37554 (ih b))
  have aux_sym_9274 : ∀ (m : ℕ) (x : _), f ((∑ i ∈ Finset.range m, σA ^ i) x) =
      (∑ i ∈ Finset.range m, h_step_47585 ^ i) (f x) := by
    intro m
    induction m with
    | zero =>
      intro x
      rw [Finset.sum_range_zero, Finset.sum_range_zero]
      exact map_zero f
    | succ m ih =>
      intro x
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      show f ((∑ i ∈ Finset.range m, σA ^ i) x + (σA ^ m) x) =
        (∑ i ∈ Finset.range m, h_step_47585 ^ i) (f x) + (h_step_47585 ^ m) (f x)
      rw [map_add, ih, hpf]
  have hsg : ∀ (m : ℕ) (x : _), g ((∑ i ∈ Finset.range m, h_step_47585 ^ i) x) =
      (∑ i ∈ Finset.range m, h_step_37554 ^ i) (g x) := by
    intro m
    induction m with
    | zero =>
      intro x
      rw [Finset.sum_range_zero, Finset.sum_range_zero]
      exact map_zero g
    | succ m ih =>
      intro x
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      show g ((∑ i ∈ Finset.range m, h_step_47585 ^ i) x + (h_step_47585 ^ m) x) =
        (∑ i ∈ Finset.range m, h_step_37554 ^ i) (g x) + (h_step_37554 ^ m) (g x)
      rw [map_add, ih, hpg]
  let K : aux_sym_190 A B C :=
    { f := f, g := g, hf := hf, hg := hg, hfg := hfg
      aux_sym_3450 := ((1 - σA : AddMonoid.End A) : A →+ A)
      aux_sym_3342 := (finsetSumDef_149 σA n : A →+ A)
      PB := ((1 - h_step_47585 : AddMonoid.End B) : B →+ B)
      aux_sym_7717 := (finsetSumDef_149 h_step_47585 n : B →+ B)
      aux_sym_5976 := ((1 - h_step_37554 : AddMonoid.End C) : C →+ C)
      aux_sym_3882 := (finsetSumDef_149 h_step_37554 n : C →+ C)
      aux_sym_6520 := fun a => by
        show f (a - σA a) = f a - h_step_47585 (f a)
        rw [map_sub, hfσ]
      aux_sym_3294 := fun a => aux_sym_9274 n a
      aux_sym_10767 := fun b => by
        show g (b - h_step_47585 b) = g b - h_step_37554 (g b)
        rw [map_sub, h_step_27942]
      aux_sym_883 := fun b => hsg n b
      fld_859 := fun b => aux_le_lem_2036 h_step_47585 n hB ⟨b, rfl⟩
      fld_2343 := fun b => aux_le_lem_4243 h_step_47585 n hB ⟨b, rfl⟩ }
  exact ⟨K.aux_decl_667, K.aux_decl_900, K.delta, K.swap.aux_decl_667, K.swap.aux_decl_900, K.swap.delta, K.aux_lem_7811,
    K.aux_lem_27249, K.aux_lem_3754, K.swap.aux_lem_7811, K.swap.aux_lem_27249, K.swap.aux_lem_3754⟩

end AuxNs3193

end AuxNs3766

end AuxNs288
