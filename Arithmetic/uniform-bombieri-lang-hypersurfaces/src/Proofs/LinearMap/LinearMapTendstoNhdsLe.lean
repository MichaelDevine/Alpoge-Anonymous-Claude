module

public import Proofs.Matrix.MatrixEnnrealEqZero

@[expose] public section

open Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs6302
universe u
open AuxStruct26 AuxStruct26.Sub aux_sym_3844

section Elements
variable {R : Type} [CommRing R] {M : AuxStruct26.{u} R} {ι : Type} [Fintype ι]

theorem aux_le_lem_3456 (f : M.subalgebraDef_25) {A B : M.Sub ι} (h : A ≤ B) : A.linearMapDef_4 f ≤ B.linearMapDef_4 f :=
  (aux_lem_23800 f).monotone_l h

theorem aux_eq_lem_11453 (f : M.subalgebraDef_25) (A : M.Sub ι) : A.linearMapDef_4 (-f) = A.linearMapDef_4 f := by
  have le : ∀ g : M.subalgebraDef_25, A.linearMapDef_4 (-g) ≤ A.linearMapDef_4 g := by
    rintro g _ ⟨x, hx, rfl⟩
    exact (A.linearMapDef_4 g).1.neg_mem ⟨x, hx, rfl⟩
  exact le_antisymm (le f) (by simpa using le (-f))

theorem aux_le_lem_6203 (f g : M.subalgebraDef_25) : (⊤ : M.Sub ι).linearMapDef_4 (f * g) ≤ (⊤ : M.Sub ι).linearMapDef_4 f := by
  rw [aux_eq_lem_2636]
  exact aux_le_lem_3456 f le_top

theorem aux_iff_lem_1954 {f : M.subalgebraDef_25} : (⊤ : M.Sub Unit).linearMapDef_4 f = ⊥ ↔ f = 0 := by
  refine ⟨fun h => Subtype.ext (LinearMap.ext fun w => ?_), fun h => h ▸ aux_sym_7480 ⊤⟩
  exact congrFun (aux_sym_334.1 (h.le ⟨fun _ => w, trivial, rfl⟩)) ()

theorem aux_eq_lem_9804 (f : M.subalgebraDef_25) : (⊤ : M.Sub ι).linearMapDef_4 f = ((⊤ : M.Sub Unit).linearMapDef_4 f).pow ι := by
  rw [← aux_eq_lem_6720, aux_eq_lem_10144]

theorem aux_eq_lem_2101 {e : M.subalgebraDef_25} (he : e * e = e) {x : ι → M.W} (hx : x ∈ ((⊤ : M.Sub ι).linearMapDef_4 e).1)
    (i : ι) : e.1 (x i) = x i := by
  obtain ⟨y, -, rfl⟩ := hx
  exact LinearMap.congr_fun (congrArg Subtype.val he) (y i)

theorem aux_eq_zero_lem_1082 {e e' : M.subalgebraDef_25} (h : e * e' = 0) {x : ι → M.W}
    (hx : x ∈ ((⊤ : M.Sub ι).linearMapDef_4 e').1) (i : ι) : e.1 (x i) = 0 := by
  obtain ⟨y, -, rfl⟩ := hx
  exact LinearMap.congr_fun (congrArg Subtype.val h) (y i)

theorem aux_eq_lem_11057 {e e' : M.subalgebraDef_25} (he : e * e = e) (aux_sym_7719 : e' * e' = e') (h : e * e' = 0)
    (h' : e' * e = 0) : (⊤ : M.Sub ι).linearMapDef_4 (e + e') = (⊤ : M.Sub ι).linearMapDef_4 e ⊔ (⊤ : M.Sub ι).linearMapDef_4 e' ∧
      (⊤ : M.Sub ι).linearMapDef_4 e ⊓ (⊤ : M.Sub ι).linearMapDef_4 e' = ⊥ := by
  refine ⟨le_antisymm (aux_le_lem_6401 e e' ⊤) (sup_le ?_ ?_), bot_unique fun x hx => aux_sym_334.2 (funext fun i => ?_)⟩
  · simpa only [add_mul, he, h', add_zero] using aux_le_lem_6203 (ι := ι) (e + e') e
  · simpa only [add_mul, aux_sym_7719, h, zero_add] using aux_le_lem_6203 (ι := ι) (e + e') e'
  · exact (aux_eq_lem_2101 he hx.1 i).symm.trans (aux_eq_zero_lem_1082 h hx.2 i)

theorem aux_eq_lem_10012 {f : M.subalgebraDef_25} (hf : Function.Injective f.1) (A : M.Sub ι) :
    A ⊓ linearMapComapDef_2 f ⊥ = ⊥ :=
  bot_unique fun _ hx => aux_sym_334.2 <| funext fun i =>
    hf ((congrFun (aux_sym_334.1 (aux_iff_lem_262.1 hx.2)) i).trans (map_zero f.1).symm)

theorem aux_iff_lem_522 (Γ : M.Sub (Unit ⊕ Unit)) (total : ∀ w, ∃ x ∈ Γ.1, x (.inl ()) = w)
    (single : ∀ x ∈ Γ.1, x (.inl ()) = 0 → x (.inr ()) = 0) :
    ∃ f : M.subalgebraDef_25, ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f.1 (x (.inl ())) := by
  choose p mem fst using total
  have value : ∀ x ∈ Γ.1, x (.inr ()) = p (x (.inl ())) (.inr ()) := fun x hx =>
    sub_eq_zero.1 (single _ (Γ.1.sub_mem hx (mem _)) (sub_eq_zero.2 (fst _).symm))
  let f : M.W →ₗ[R] M.W :=
    { toFun w := p w (.inr ())
      map_add' v w := by
        have := value _ (Γ.1.add_mem (mem v) (mem w))
        rw [Pi.add_apply, Pi.add_apply, fst, fst] at this
        exact this.symm
      map_smul' c w := by
        have := value _ (Γ.1.smul_mem c (mem w))
        rw [Pi.smul_apply, Pi.smul_apply, fst] at this
        exact this.symm }
  have graph : ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f (x (.inl ())) := fun x => ⟨value x, fun h => by
    have aux_sym_1626 : x = p (x (.inl ())) := funext fun
      | .inl () => (fst _).symm
      | .inr () => h
    exact aux_sym_1626 ▸ mem _⟩
  exact ⟨⟨f, Γ.1, Γ.2, graph⟩, graph⟩

theorem aux_eq_lem_12115 (f : M.subalgebraDef_25) : (aux_sym_38 f).map (aux_sym_10991 R Sum.inl) = (⊤ : M.Sub Unit) :=
  top_unique fun y _ => aux_iff_lem_1537.2 ⟨Sum.elim y fun _ => f.1 (y ()), aux_iff_lem_50.2 rfl, rfl⟩

theorem aux_eq_lem_15373 (f g : M.subalgebraDef_25) :
    (aux_sym_38 f ⊓ aux_sym_38 g).map (aux_sym_10991 R Sum.inl) = (⊥ : M.Sub Unit).linearMapComapDef_2 (f - g) := by
  refine Sub.ext fun y => aux_iff_lem_1537.trans ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact aux_sym_334.2 (funext fun _ => sub_eq_zero.2 ((aux_iff_lem_50.1 hx.1).symm.trans (aux_iff_lem_50.1 hx.2)))
  · exact ⟨Sum.elim y fun _ => f.1 (y ()), ⟨aux_iff_lem_50.2 rfl, aux_iff_lem_50.2
      (sub_eq_zero.1 (congrFun (aux_sym_334.1 (aux_iff_lem_262.1 hy)) ()))⟩, rfl⟩
end Elements

section h_step_37960
variable {R : Type} [CommRing R] {M : aux_sym_3844.{u} R} {ι : Type} [Fintype ι]

theorem aux_le_lem_6733 (A B : M.Sub ι) : aux_sym_6360 (A ⊔ B) ≤ aux_sym_6360 A + aux_sym_6360 B := by
  linarith [aux_eq_lem_14465 A B, aux_le_lem_9167 (A ⊓ B)]

theorem aux_le_lem_635 (f : M.toAuxStruct26.subalgebraDef_25) (S : M.Sub ι) : aux_sym_6360 (M := M) (S.linearMapDef_4 f) ≤ aux_sym_6360 S := by
  linarith [aux_eq_lem_3533 f S, aux_le_lem_9167 (M := M) (S ⊓ linearMapComapDef_2 f ⊥)]

theorem aux_eq_lem_5969 {f : M.toAuxStruct26.subalgebraDef_25} (hf : Function.Injective f.1) (S : M.Sub ι) :
    aux_sym_6360 (M := M) (S.linearMapDef_4 f) = aux_sym_6360 S := by
  rw [aux_eq_lem_3533 f S, aux_eq_lem_10012 hf, aux_eq_zero_lem_1398, add_zero]

theorem aux_lem_7921 (Γ : M.Sub (Unit ⊕ Unit)) (h₁ : aux_sym_6360 (Γ.map (aux_sym_10991 R Sum.inl) : M.Sub Unit) = M.aux_sym_127)
    (h₂ : aux_sym_6360 Γ = M.aux_sym_127) : ∃ f : M.toAuxStruct26.subalgebraDef_25, ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f.1 (x (.inl ())) := by
  have aux_sym_1139 : (Γ.map (aux_sym_10991 R Sum.inl) : M.Sub Unit) = ⊤ := aux_sym_7861.aux_eq_lem_10454 (L := M.Sub Unit) h₁.ge
  have split := eq_of_matrix_lem_354 (aux_sym_10991 R (Sum.inl : Unit → Unit ⊕ Unit)) Γ
  have ker : Γ ⊓ Sub.aux_sym_254 (aux_sym_10991 R Sum.inl) (⊥ : M.Sub Unit) = ⊥ :=
    aux_sym_7861.aux_eq_lem_16269 (L := M.Sub (Unit ⊕ Unit)) (by rw [aux_eq_lem_4150]; linarith)
  refine aux_iff_lem_522 Γ (fun w => ?_) fun x hx h => ?_
  · obtain ⟨x, hx, e⟩ := aux_iff_lem_1537.1 (aux_sym_1139.ge (aux_lem_554 fun _ => w))
    exact ⟨x, hx, congrFun e ()⟩
  · exact congrFun (aux_sym_334.1 (ker.le ⟨hx, aux_iff_lem_777.2 (aux_sym_334.2 (funext fun _ => h))⟩)) _

theorem aux_eq_lem_4294 {f : M.toAuxStruct26.subalgebraDef_25} {G : M.Sub (Unit ⊕ Unit)} (h : G ≤ aux_sym_38 f) :
    aux_sym_6360 (G.map (aux_sym_10991 R Sum.inl) : M.Sub Unit) = aux_sym_6360 G := by
  have ker : G ⊓ Sub.aux_sym_254 (aux_sym_10991 R Sum.inl) (⊥ : M.Sub Unit) = ⊥ := bot_unique fun x hx => by
    have fst : x (.inl ()) = 0 := congrFun (aux_sym_334.1 (aux_iff_lem_777.1 hx.2)) ()
    refine aux_sym_334.2 (funext fun
      | .inl () => fst
      | .inr () => by rw [aux_iff_lem_50.1 (h hx.1), fst, map_zero]; rfl)
  rw [eq_of_matrix_lem_354 (aux_sym_10991 R (Sum.inl : Unit → Unit ⊕ Unit)) G, ker, aux_eq_zero_lem_1398, add_zero]

theorem aux_eq_lem_15430 (f : M.toAuxStruct26.subalgebraDef_25) : aux_sym_6360 (M := M) (aux_sym_38 f) = M.aux_sym_127 := by
  rw [← aux_eq_lem_4294 le_rfl, aux_eq_lem_12115, aux_sym_3844.aux_sym_127]

theorem aux_lem_20932 (f g : M.toAuxStruct26.subalgebraDef_25) : AuxStruct315.aux_decl_247 (L := M.Sub (Unit ⊕ Unit)) (aux_sym_38 f) (aux_sym_38 g) =
    2 * aux_sym_6360 ((⊤ : M.Sub Unit).linearMapDef_4 (f - g) : M.Sub Unit) := by
  have meet := aux_eq_lem_4294 (M := M) (inf_le_left : aux_sym_38 f ⊓ aux_sym_38 g ≤ aux_sym_38 f)
  have aux_sym_4634 := aux_eq_lem_14465 (M := M) (aux_sym_38 f) (aux_sym_38 g)
  have rank := aux_eq_lem_3533 (f - g) (⊤ : M.Sub Unit)
  rw [aux_eq_lem_15373] at meet
  rw [aux_eq_lem_15430, aux_eq_lem_15430, aux_sym_3844.aux_sym_127] at aux_sym_4634
  rw [top_inf_eq] at rank
  rw [AuxStruct315.aux_decl_247, aux_eq_lem_4150, aux_eq_lem_4150]
  linarith

theorem aux_le_lem_7417 (f g : M.toAuxStruct26.subalgebraDef_25) (S : M.Sub ι) : AuxStruct315.rel (S.linearMapDef_4 f : M.Sub ι) (S.linearMapDef_4 g) ≤
    Fintype.card ι * aux_sym_6360 ((⊤ : M.Sub Unit).linearMapDef_4 (f - g) : M.Sub Unit) := by
  have le : S.linearMapDef_4 f ≤ S.linearMapDef_4 g ⊔ (⊤ : M.Sub ι).linearMapDef_4 (f - g) := by
    have := aux_le_lem_6401 g (f - g) S
    rw [add_sub_cancel] at this
    exact this.trans (sup_le_sup_left (aux_le_lem_3456 _ le_top) _)
  have := (aux_le_lem_1915 (M := M) (sup_le le le_sup_left)).trans (aux_le_lem_6733 _ _)
  rw [aux_eq_lem_9804, aux_lem_27474] at this
  rw [AuxStruct315.aux_eq_lem_12754, aux_eq_lem_4150, aux_eq_lem_4150]
  linarith

theorem aux_lem_21994 (f : ℕ → M.toAuxStruct26.subalgebraDef_25)
    (h : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, aux_sym_6360 (Sub.linearMapDef_4 (f m - f n) (⊤ : M.Sub Unit)) < ε) :
    ∃ g : M.toAuxStruct26.subalgebraDef_25, Tendsto (fun n => aux_sym_6360 (Sub.linearMapDef_4 (f n - g) (⊤ : M.Sub Unit))) atTop (𝓝 0) := by
  obtain ⟨Γ, lim⟩ := AuxStruct315.aux_lem_21994 (L := M.Sub (Unit ⊕ Unit)) (fun n => aux_sym_38 (f n)) fun ε hε =>
    (h _ (half_pos hε)).imp fun N hN m hm n hn => by linarith [aux_lem_20932 (f m) (f n), hN m hm n hn]
  have length : aux_sym_6360 Γ = M.aux_sym_127 := by
    refine (abs_sub_nonpos.1 (ge_of_tendsto' lim fun n => ?_)).symm
    simpa only [aux_eq_lem_4150, aux_eq_lem_15430] using AuxStruct315.aux_le_lem_3476 (L := M.Sub _) (aux_sym_38 (f n)) Γ
  have aux_sym_1139 : aux_sym_6360 (Γ.map (aux_sym_10991 R Sum.inl) : M.Sub Unit) = M.aux_sym_127 := by
    refine (abs_sub_nonpos.1 (ge_of_tendsto' lim fun n => le_trans ?_ (le_of_matrix_lem_186 (aux_sym_10991 R Sum.inl) _ Γ))).symm
    rw [aux_eq_lem_12115]
    exact AuxStruct315.aux_le_lem_3476 (L := M.Sub Unit) ⊤ (Γ.map (aux_sym_10991 R Sum.inl))
  obtain ⟨g, hg⟩ := aux_lem_7921 Γ aux_sym_1139 length
  obtain rfl : Γ = aux_sym_38 g := Sub.ext fun x => (hg x).trans aux_iff_lem_50.symm
  simp only [aux_lem_20932] at lim
  exact ⟨g, by simpa using lim.const_mul 2⁻¹⟩
end h_step_37960

end aux_sym_4249.AuxNs6302
