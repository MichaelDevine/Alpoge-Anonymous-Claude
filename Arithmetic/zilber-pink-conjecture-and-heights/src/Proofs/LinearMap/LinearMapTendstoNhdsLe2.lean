module

public import Proofs.Matrix.MatrixEnnrealEqZero2

@[expose] public section

open Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs6302
universe u
open AuxStruct26 AuxStruct26.Sub aux_sym_3844

section Elements
variable {R : Type} [CommRing R] {M : AuxStruct26.{u} R} {ι : Type} [Fintype ι]

theorem aux_le_lem_3456 (f : M.subalgebraDef_25) {A B : M.Sub ι} (h : A ≤ B) : A.linearMapDef_4 f ≤ B.linearMapDef_4 f :=
  (AuxStruct26.Sub.aux_lem_23800 f).monotone_l h

theorem aux_eq_lem_11453 (f : M.subalgebraDef_25) (A : M.Sub ι) : A.linearMapDef_4 (-f) = A.linearMapDef_4 f := by
  refine AuxStruct26.Sub.ext fun y => ?_
  simp only [AuxStruct26.Sub.aux_iff_lem_152]
  constructor <;> rintro ⟨x, hx, rfl⟩ <;> exact ⟨-x, A.1.neg_mem hx, by funext i; simp⟩

theorem aux_le_lem_6203 (f g : M.subalgebraDef_25) :
    (⊤ : M.Sub ι).linearMapDef_4 (f * g) ≤ (⊤ : M.Sub ι).linearMapDef_4 f :=
  (AuxStruct26.Sub.aux_eq_lem_2636 f g ⊤).trans_le (aux_le_lem_3456 f le_top)

theorem aux_iff_lem_1954 {f : M.subalgebraDef_25} : (⊤ : M.Sub Unit).linearMapDef_4 f = ⊥ ↔ f = 0 := by
  refine ⟨fun h => Subtype.ext (LinearMap.ext fun w => ?_), fun h => h ▸ AuxStruct26.Sub.aux_sym_7480 _⟩
  have hw :=
    AuxStruct26.Sub.aux_iff_lem_969.1 h.le _ (AuxStruct26.Sub.aux_iff_lem_152.2 ⟨fun _ : Unit => w, AuxStruct26.Sub.aux_lem_554 _, rfl⟩)
  exact congrFun (AuxStruct26.Sub.aux_sym_334.1 hw) ()

theorem aux_eq_lem_9804 (f : M.subalgebraDef_25) :
    (⊤ : M.Sub ι).linearMapDef_4 f = ((⊤ : M.Sub Unit).linearMapDef_4 f).pow ι := by
  simpa using AuxStruct26.Sub.aux_eq_lem_6720 (ι := ι) f ⊤

theorem aux_eq_lem_2101 {e : M.subalgebraDef_25} (he : e * e = e) {x : ι → M.W}
    (hx : x ∈ ((⊤ : M.Sub ι).linearMapDef_4 e).1) (i : ι) : e.1 (x i) = x i := by
  obtain ⟨y, -, rfl⟩ := AuxStruct26.Sub.aux_iff_lem_152.1 hx
  exact LinearMap.congr_fun (congrArg Subtype.val he) (y i)

theorem aux_eq_zero_lem_1082 {e e' : M.subalgebraDef_25} (h : e * e' = 0) {x : ι → M.W}
    (hx : x ∈ ((⊤ : M.Sub ι).linearMapDef_4 e').1) (i : ι) : e.1 (x i) = 0 := by
  obtain ⟨y, -, rfl⟩ := AuxStruct26.Sub.aux_iff_lem_152.1 hx
  exact LinearMap.congr_fun (congrArg Subtype.val h) (y i)

theorem aux_eq_lem_11057 {e e' : M.subalgebraDef_25} (he : e * e = e) (aux_sym_7719 : e' * e' = e') (h : e * e' = 0)
    (h' : e' * e = 0) :
    (⊤ : M.Sub ι).linearMapDef_4 (e + e') = (⊤ : M.Sub ι).linearMapDef_4 e ⊔ (⊤ : M.Sub ι).linearMapDef_4 e' ∧
      (⊤ : M.Sub ι).linearMapDef_4 e ⊓ (⊤ : M.Sub ι).linearMapDef_4 e' = ⊥ := by
  refine ⟨le_antisymm (AuxStruct26.Sub.aux_le_lem_6401 _ _ _) (sup_le ?_ ?_), eq_bot_iff.2 ?_⟩ <;>
    refine AuxStruct26.Sub.aux_iff_lem_969.2 fun x hx => ?_
  · exact AuxStruct26.Sub.aux_iff_lem_152.2 ⟨x, AuxStruct26.Sub.aux_lem_554 _, funext fun i => by
      simp [aux_eq_lem_2101 he hx, aux_eq_zero_lem_1082 h' hx]⟩
  · exact AuxStruct26.Sub.aux_iff_lem_152.2 ⟨x, AuxStruct26.Sub.aux_lem_554 _, funext fun i => by
      simp [aux_eq_lem_2101 aux_sym_7719 hx, aux_eq_zero_lem_1082 h hx]⟩
  · rw [AuxStruct26.Sub.aux_iff_lem_49] at hx
    exact AuxStruct26.Sub.aux_sym_334.2 (funext fun i =>
      (aux_eq_lem_2101 he hx.1 i).symm.trans (aux_eq_zero_lem_1082 h hx.2 i))

theorem aux_eq_lem_10012 {f : M.subalgebraDef_25} (hf : Function.Injective f.1) (A : M.Sub ι) :
    A ⊓ linearMapComapDef_2 f ⊥ = ⊥ := by
  refine eq_bot_iff.2 (AuxStruct26.Sub.aux_iff_lem_969.2 fun x hx => AuxStruct26.Sub.aux_sym_334.2 (funext fun i => hf ?_))
  rw [AuxStruct26.Sub.aux_iff_lem_49, AuxStruct26.Sub.aux_iff_lem_262, AuxStruct26.Sub.aux_sym_334] at hx
  simpa using congrFun hx.2 i

theorem aux_iff_lem_522 (Γ : M.Sub (Unit ⊕ Unit)) (total : ∀ w, ∃ x ∈ Γ.1, x (.inl ()) = w)
    (single : ∀ x ∈ Γ.1, x (.inl ()) = 0 → x (.inr ()) = 0) :
    ∃ f : M.subalgebraDef_25, ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f.1 (x (.inl ())) := by
  have uniq : ∀ x ∈ Γ.1, ∀ y ∈ Γ.1, x (.inl ()) = y (.inl ()) → x (.inr ()) = y (.inr ()) :=
    fun x hx y hy hxy => by simpa [sub_eq_zero] using single _ (Γ.1.sub_mem hx hy) (by simp [hxy])
  choose c hc h_step_19795 using total
  let g : M.W →ₗ[R] M.W :=
    { toFun := fun w => c w (.inr ())
      map_add' := fun a b => by
        simpa using uniq _ (hc (a + b)) _ (Γ.1.add_mem (hc a) (hc b)) (by simp [h_step_19795])
      map_smul' := fun r a => by
        simpa using uniq _ (hc (r • a)) _ (Γ.1.smul_mem r (hc a)) (by simp [h_step_19795]) }
  have key : ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = g (x (.inl ())) := fun x =>
    ⟨fun hx => uniq x hx _ (hc _) (h_step_19795 _).symm, fun hx => by
      convert hc (x (.inl ()))
      ext (⟨⟨⟩⟩ | ⟨⟨⟩⟩)
      exacts [(h_step_19795 _).symm, hx]⟩
  exact ⟨⟨g, Γ.1, Γ.2, key⟩, key⟩

theorem aux_eq_lem_12115 (f : M.subalgebraDef_25) : (aux_sym_38 f).map (aux_sym_10991 R Sum.inl) = (⊤ : M.Sub Unit) := by
  refine eq_top_iff.2 (AuxStruct26.Sub.aux_iff_lem_969.2 fun y _ =>
    AuxStruct26.Sub.aux_iff_lem_1537.2 ⟨Sum.elim y fun _ => f.1 (y ()), AuxStruct26.aux_iff_lem_50.2 rfl, rfl⟩)

theorem aux_eq_lem_15373 (f g : M.subalgebraDef_25) :
    (aux_sym_38 f ⊓ aux_sym_38 g).map (aux_sym_10991 R Sum.inl) = (⊥ : M.Sub Unit).linearMapComapDef_2 (f - g) := by
  refine AuxStruct26.Sub.ext fun y => ?_
  rw [AuxStruct26.Sub.aux_iff_lem_1537, AuxStruct26.Sub.aux_iff_lem_262, AuxStruct26.Sub.aux_sym_334]
  simp only [AuxStruct26.Sub.aux_iff_lem_49, AuxStruct26.aux_iff_lem_50]
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    exact funext fun _ => show f.1 _ - g.1 _ = 0 from sub_eq_zero.2 (h1.symm.trans h2)
  · exact fun hy => ⟨Sum.elim y fun _ => f.1 (y ()), ⟨rfl, sub_eq_zero.1 (congrFun hy ())⟩, rfl⟩
end Elements

section h_step_37960
variable {R : Type} [CommRing R] {M : aux_sym_3844.{u} R} {ι : Type} [Fintype ι]

theorem aux_le_lem_6733 (A B : M.Sub ι) : aux_sym_6360 (A ⊔ B) ≤ aux_sym_6360 A + aux_sym_6360 B := by
  linarith [aux_eq_lem_14465 A B, aux_le_lem_9167 (A ⊓ B)]

theorem aux_le_lem_635 (f : M.toAuxStruct26.subalgebraDef_25) (S : M.Sub ι) : aux_sym_6360 (M := M) (S.linearMapDef_4 f) ≤ aux_sym_6360 S := by
  linarith [aux_eq_lem_3533 f S, aux_le_lem_9167 (S ⊓ AuxStruct26.Sub.linearMapComapDef_2 f ⊥)]

theorem aux_eq_lem_5969 {f : M.toAuxStruct26.subalgebraDef_25} (hf : Function.Injective f.1) (S : M.Sub ι) :
    aux_sym_6360 (M := M) (S.linearMapDef_4 f) = aux_sym_6360 S := by
  simpa [aux_eq_lem_10012 hf, aux_eq_zero_lem_1398] using (aux_eq_lem_3533 f S).symm

theorem aux_eq_lem_4294 {f : M.toAuxStruct26.subalgebraDef_25} {G : M.Sub (Unit ⊕ Unit)} (h : G ≤ aux_sym_38 f) :
    aux_sym_6360 (G.map (aux_sym_10991 R Sum.inl) : M.Sub Unit) = aux_sym_6360 G := by
  have hk : G ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_10991 R Sum.inl) (⊥ : M.Sub Unit) = ⊥ := by
    refine eq_bot_iff.2 (AuxStruct26.Sub.aux_iff_lem_969.2 fun x hx => AuxStruct26.Sub.aux_sym_334.2 ?_)
    rw [AuxStruct26.Sub.aux_iff_lem_49, AuxStruct26.Sub.aux_iff_lem_777, AuxStruct26.Sub.aux_sym_334] at hx
    have h0 : x (.inl ()) = 0 := congrFun hx.2 ()
    have h1 := AuxStruct26.aux_iff_lem_50.1 (AuxStruct26.Sub.aux_iff_lem_969.1 h _ hx.1)
    ext (⟨⟨⟩⟩ | ⟨⟨⟩⟩) <;> simp [h1, h0]
  rw [eq_of_matrix_lem_354 (aux_sym_10991 R Sum.inl) G, hk, aux_eq_zero_lem_1398, add_zero]

theorem aux_eq_lem_15430 (f : M.toAuxStruct26.subalgebraDef_25) : aux_sym_6360 (M := M) (aux_sym_38 f) = M.aux_sym_127 := by
  rw [← aux_eq_lem_4294 (le_refl (aux_sym_38 f)), aux_eq_lem_12115]
  rfl

theorem aux_lem_7921 (Γ : M.Sub (Unit ⊕ Unit)) (h₁ : aux_sym_6360 (Γ.map (aux_sym_10991 R Sum.inl) : M.Sub Unit) = M.aux_sym_127)
    (h₂ : aux_sym_6360 Γ = M.aux_sym_127) : ∃ f : M.toAuxStruct26.subalgebraDef_25, ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f.1 (x (.inl ())) := by
  have aux_sym_5181 : Γ ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_10991 R Sum.inl) (⊥ : M.Sub Unit) = ⊥ :=
    (aux_eq_lem_8229 bot_le (by rw [aux_eq_zero_lem_1398]; linarith [eq_of_matrix_lem_354 (aux_sym_10991 R Sum.inl) Γ])).symm
  refine aux_iff_lem_522 (M := M.toAuxStruct26) Γ (fun w => ?_) (fun x hx h0 => ?_)
  · obtain ⟨x, hx, hxw⟩ := AuxStruct26.Sub.aux_iff_lem_1537.1 (AuxStruct26.Sub.aux_iff_lem_969.1
      (aux_eq_lem_8229 le_top h₁.ge).ge _ (AuxStruct26.Sub.aux_lem_554 fun _ : Unit => w))
    exact ⟨x, hx, congrFun hxw ()⟩
  · have hx' := AuxStruct26.Sub.aux_iff_lem_969.1 aux_sym_5181.le x
      (AuxStruct26.Sub.aux_iff_lem_49.2 ⟨hx, AuxStruct26.Sub.aux_iff_lem_777.2 (AuxStruct26.Sub.aux_sym_334.2 (funext fun _ => h0))⟩)
    exact congrFun (AuxStruct26.Sub.aux_sym_334.1 hx') _

theorem aux_lem_20932 (f g : M.toAuxStruct26.subalgebraDef_25) : AuxStruct315.aux_decl_247 (L := M.Sub (Unit ⊕ Unit)) (aux_sym_38 f) (aux_sym_38 g) =
    2 * aux_sym_6360 ((⊤ : M.Sub Unit).linearMapDef_4 (f - g) : M.Sub Unit) := by
  have hA := aux_eq_lem_15373 f g ▸ aux_eq_lem_4294 (G := aux_sym_38 f ⊓ aux_sym_38 g) inf_le_left
  have hk := aux_eq_lem_3533 (f - g) (⊤ : M.Sub Unit)
  rw [top_inf_eq] at hk
  have hm : aux_sym_6360 (⊤ : M.Sub Unit) = M.aux_sym_127 := rfl
  rw [AuxStruct315.aux_decl_247, aux_eq_lem_4150, aux_eq_lem_4150]
  linarith [aux_eq_lem_14465 (aux_sym_38 f) (aux_sym_38 g), aux_eq_lem_15430 f, aux_eq_lem_15430 g]

theorem aux_le_lem_7417 (f g : M.toAuxStruct26.subalgebraDef_25) (S : M.Sub ι) :
    AuxStruct315.rel (S.linearMapDef_4 f : M.Sub ι) (S.linearMapDef_4 g) ≤
    Fintype.card ι * aux_sym_6360 ((⊤ : M.Sub Unit).linearMapDef_4 (f - g) : M.Sub Unit) := by
  have hAB : (S.linearMapDef_4 f : M.Sub ι) ≤ S.linearMapDef_4 g ⊔ (⊤ : M.Sub ι).linearMapDef_4 (f - g) := by
    simpa using (AuxStruct26.Sub.aux_le_lem_6401 g (f - g) S).trans (sup_le_sup_left (aux_le_lem_3456 _ le_top) _)
  have hC := aux_lem_27474 (M := M) (ι := ι) ((⊤ : M.Sub Unit).linearMapDef_4 (f - g))
  rw [← aux_eq_lem_9804] at hC
  rw [AuxStruct315.rel, aux_eq_lem_4150, aux_eq_lem_4150]
  linarith [aux_eq_lem_14465 (S.linearMapDef_4 f : M.Sub ι) (S.linearMapDef_4 g), aux_le_lem_1915 (sup_le hAB le_sup_left),
    aux_le_lem_6733 (S.linearMapDef_4 g : M.Sub ι) ((⊤ : M.Sub ι).linearMapDef_4 (f - g))]

theorem aux_lem_21994 (f : ℕ → M.toAuxStruct26.subalgebraDef_25)
    (h : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, aux_sym_6360 (Sub.linearMapDef_4 (f m - f n) (⊤ : M.Sub Unit)) < ε) :
    ∃ g : M.toAuxStruct26.subalgebraDef_25,
      Tendsto (fun n => aux_sym_6360 (Sub.linearMapDef_4 (f n - g) (⊤ : M.Sub Unit))) atTop (𝓝 0) := by
  obtain ⟨Γ, hΓ⟩ := AuxStruct315.aux_lem_21994 (fun n => (aux_sym_38 (f n) : M.Sub (Unit ⊕ Unit))) fun ε hε => by
    obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
    exact ⟨N, fun m hm n hn => by simp only [aux_lem_20932]; linarith [hN m hm n hn]⟩
  have hm : aux_sym_6360 (⊤ : M.Sub Unit) = M.aux_sym_127 := rfl
  have hd : ∀ n, |M.aux_sym_127 - aux_sym_6360 Γ| ≤ AuxStruct315.aux_decl_247 (L := M.Sub (Unit ⊕ Unit)) (aux_sym_38 (f n)) Γ :=
    fun n => by simpa [aux_eq_lem_4150, aux_eq_lem_15430] using AuxStruct315.aux_le_lem_3476 (aux_sym_38 (f n)) Γ
  have hd' : ∀ n, M.aux_sym_127 - aux_sym_6360 (Γ.map (aux_sym_10991 R Sum.inl) : M.Sub Unit) ≤
      AuxStruct315.aux_decl_247 (L := M.Sub (Unit ⊕ Unit)) (aux_sym_38 (f n)) Γ := fun n => by
    have h1 := le_of_matrix_lem_186 (aux_sym_10991 R Sum.inl) (aux_sym_38 (f n)) Γ
    rw [aux_eq_lem_12115, aux_eq_lem_3923 le_top] at h1
    linarith
  have e₂ : aux_sym_6360 Γ = M.aux_sym_127 := by linarith [abs_nonpos_iff.1 (ge_of_tendsto' hΓ hd)]
  have e₁ : aux_sym_6360 (Γ.map (aux_sym_10991 R Sum.inl) : M.Sub Unit) = M.aux_sym_127 :=
    le_antisymm (aux_le_lem_1915 le_top) (by linarith [ge_of_tendsto' hΓ hd'])
  obtain ⟨g, hg⟩ := aux_lem_7921 Γ e₁ e₂
  have h_step_2483 : aux_sym_38 g = Γ := AuxStruct26.Sub.ext fun x => by rw [AuxStruct26.aux_iff_lem_50, hg]
  exact ⟨g, by simpa [← h_step_2483, aux_lem_20932] using hΓ.div_const 2⟩
end h_step_37960

end aux_sym_4249.AuxNs6302
