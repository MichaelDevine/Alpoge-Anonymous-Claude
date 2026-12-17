import Proofs.Matrix.MatrixDetTrace6

set_option autoImplicit false
namespace aux_sym_2832
variable {A : Type} (X : Set A) (𝓕 : Set (A → ℂ)) (aux_sym_1043 : Set A → Prop)

def auxDef_5437 : Prop := ∀ V, auxDef_14139 X 𝓕 V → ∃ 𝒬 : Set (Set A), 𝒬.Finite ∧ (∀ Q ∈ 𝒬, aux_sym_1043 Q ∧ Q ⊆ V) ∧
  ∀ S, aux_sym_1043 S → S ⊆ V → ∃ Q ∈ 𝒬, S ⊆ Q
def auxDef_10363 : Prop := ∀ V S, auxDef_14139 X 𝓕 V → IsLeast {S | aux_sym_1043 S ∧ V ⊆ S} S → ∃ 𝒬 : Set (Set A), 𝒬.Finite ∧
  (∀ Q ∈ 𝒬, auxDef_14139 X 𝓕 Q ∧ Q ⊂ V) ∧ ∀ T, aux_sym_1043 T → dim X 𝓕 T + dim X 𝓕 V < dim X 𝓕 S → V ∩ T ⊆ ⋃₀ 𝒬

variable {X 𝓕 aux_sym_1043} {R : A → A → Prop} {N : ℕ}
theorem aux_sym_223.aux_sym_60 {W : Set A} (h : aux_sym_223 X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := h
  exact fun _ a => a.1
theorem aux_sym_5012 (hb : IsGreatest (aux_decl_20 X 𝓕 X) N) (W : Set A) : N ∈ upperBounds (aux_decl_20 X 𝓕 W) :=
  fun _ ⟨c, a, b⟩ => hb.2 ⟨c, a, fun i => ⟨(b i).1, (b i).1.1.aux_sym_60⟩⟩
theorem aux_sym_6367 (hb : IsGreatest (aux_decl_20 X 𝓕 X) N) {W W' : Set A} (h : W ⊆ W') : dim X 𝓕 W ≤ dim X 𝓕 W' :=
  csSup_le' fun _ ⟨c, a, b⟩ => le_csSup ⟨N, aux_sym_5012 hb W'⟩ ⟨c, a, fun i => ⟨(b i).1, (b i).2.trans h⟩⟩
theorem aux_sym_5685 (hb : IsGreatest (aux_decl_20 X 𝓕 X) N) {W W' : Set A} (hW : auxDef_14139 X 𝓕 W) (hW' : auxDef_14139 X 𝓕 W')
    (h : W ⊂ W') : dim X 𝓕 W < dim X 𝓕 W' := by
  obtain ⟨c, a, b⟩ : dim X 𝓕 W ∈ aux_decl_20 X 𝓕 W := Nat.sSup_mem
    ⟨0, fun _ => W, fun i j e => absurd e (by omega), fun _ => ⟨hW, subset_rfl⟩⟩ ⟨N, aux_sym_5012 hb W⟩
  refine le_csSup ⟨N, aux_sym_5012 hb W'⟩ ⟨Fin.snoc c W', Fin.strictMono_iff_lt_succ.2 fun i => ?_, fun i => ?_⟩
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa using (b _).2.trans_ssubset h
    · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact a i.castSucc_lt_succ
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa using hW'
    · simpa using ⟨(b i).1, (b i).2.trans h.subset⟩
theorem aux_lem_3619 (hb : IsGreatest (aux_decl_20 X 𝓕 X) N) {W S : Set A} (h : IsLeast {S | aux_sym_1043 S ∧ W ⊆ S} S) :
    aux_sym_3781 X 𝓕 aux_sym_1043 W = dim X 𝓕 S - dim X 𝓕 W := by
  have : IsLeast {n | ∃ S, aux_sym_1043 S ∧ W ⊆ S ∧ dim X 𝓕 S = n} (dim X 𝓕 S) :=
    ⟨⟨S, h.1.1, h.1.2, rfl⟩, fun n ⟨T, a, b, c⟩ => c ▸ aux_sym_6367 hb (h.2 ⟨a, b⟩)⟩
  rw [aux_sym_3781, this.csInf_eq]
theorem aux_le_lem_1181 (hb : IsGreatest (aux_decl_20 X 𝓕 X) N) {V P : Set A} (hP : auxDef_14139 X 𝓕 P) (h : P ⊆ V) :
    ∃ W, auxDef_1201 X 𝓕 aux_sym_1043 V W ∧ P ⊆ W ∧ aux_sym_3781 X 𝓕 aux_sym_1043 W ≤ aux_sym_3781 X 𝓕 aux_sym_1043 P := by
  have aux_sym_2926 : BddAbove (dim X 𝓕 '' {W | auxDef_14139 X 𝓕 W ∧ W ⊆ V ∧ P ⊆ W ∧ aux_sym_3781 X 𝓕 aux_sym_1043 W ≤ aux_sym_3781 X 𝓕 aux_sym_1043 P}) :=
    ⟨N, by rintro _ ⟨W, -, rfl⟩; exact csSup_le' (aux_sym_5012 hb W)⟩
  obtain ⟨W, ⟨a, b, c, d⟩, e⟩ := Nat.sSup_mem (Set.Nonempty.image _ ⟨P, by exact ⟨hP, h, subset_rfl, le_rfl⟩⟩) aux_sym_2926
  refine ⟨W, ⟨a, b, fun W' x y z => not_le.1 fun hn => ?_⟩, c, d⟩
  exact absurd (le_csSup aux_sym_2926 ⟨W', ⟨x, z, c.trans y.subset, hn.trans d⟩, rfl⟩) (e ▸ not_le.2 (aux_sym_5685 hb a x y))

theorem AuxNs6434.aux_lem_12604 (h : AuxNs6434 X 𝓕 aux_sym_1043 R N) : auxDef_5437 X 𝓕 aux_sym_1043 := by
  obtain ⟨⟨-, -, h1, hb, h2⟩, h3, -⟩ := h
  refine fun V hV => ⟨_, (h3 V hV).subset (fun _ a => a.1 : {W | auxDef_1201 X 𝓕 aux_sym_1043 V W ∧ aux_sym_1043 W} ⊆ _),
    fun Q a => ⟨a.2, a.1.2.1⟩, fun S a b => ?_⟩
  obtain ⟨W, aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ := aux_le_lem_1181 (aux_sym_1043 := aux_sym_1043) hb (h1 S a) b
  obtain ⟨T, hT⟩ := h2 W aux_sym_3055.1
  rw [aux_lem_3619 hb hT, aux_lem_3619 hb (S := S) ⟨⟨a, subset_rfl⟩, fun _ x => x.2⟩] at aux_sym_9490
  refine ⟨W, ⟨aux_sym_3055, ?_⟩, aux_sym_2416⟩
  by_cases e : W = T
  · exact e ▸ hT.1.1
  · have := aux_sym_5685 hb aux_sym_3055.1 (h1 T hT.1.1) (hT.1.2.ssubset_of_ne e)
    omega
theorem AuxNs6434.aux_lem_8055 (h : AuxNs6434 X 𝓕 aux_sym_1043 R N) (hR : ∀ p ∈ X, R p p) : auxDef_10363 X 𝓕 aux_sym_1043 := by
  obtain ⟨⟨h0, hc, h1, hb, h2⟩, h3, -⟩ := h
  refine fun V S hV hS => ⟨_, (h3 V hV).subset (fun _ a => a.1 : {W | auxDef_1201 X 𝓕 aux_sym_1043 V W ∧ W ≠ V} ⊆ _),
    fun Q a => ⟨a.1.1, a.1.2.1.ssubset_of_ne a.2⟩, fun T a b p hp => ?_⟩
  have sub : ∀ W, aux_sym_223 X 𝓕 W → p ∈ W → aux_decl_443 R {p} ⊆ W := fun W x y q ⟨p', aux_sym_7014, aux_sym_619⟩ => hc W x ▸ ⟨p', aux_sym_7014 ▸ y, aux_sym_619⟩
  have hP := h0 p (hV.1.aux_sym_60 hp.1)
  obtain ⟨W, aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ := aux_le_lem_1181 (aux_sym_1043 := aux_sym_1043) hb hP (sub V hV.1 hp.1)
  obtain ⟨T', hT⟩ := h2 _ hP
  have := aux_sym_6367 hb (hT.2 ⟨a, sub T (h1 T a).1 hp.2⟩)
  refine ⟨W, ⟨aux_sym_3055, fun e => ?_⟩, aux_sym_2416 ⟨p, rfl, hR p (hV.1.aux_sym_60 hp.1)⟩⟩
  rw [e, aux_lem_3619 hb hS, aux_lem_3619 hb hT] at aux_sym_9490
  omega
end aux_sym_2832
