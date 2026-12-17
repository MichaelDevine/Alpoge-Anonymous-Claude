module

public import Proofs.Matrix.MatrixEnnrealEqZero2
public import Proofs.Topology.TendstoNhdsFilterEq6

@[expose] public section

open Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs6263
open AuxStruct315 AuxStruct26 aux_sym_3844
open OrderDual (ofDual toDual)
universe u

@[reducible] private def auxDef_12435 (L : Type*) [Lattice L] [AuxStruct315 L] : AuxStruct315 Lᵒᵈ where
  val a := -val (ofDual a)
  aux_sym_4634 a b := by
    rw [← neg_add, ← neg_add, ← AuxStruct315.aux_sym_4634 (ofDual a), add_comm]; rfl
  strict a b h := neg_lt_neg (AuxStruct315.strict (show ofDual b < ofDual a from h))
  up a ha := fun ⟨m, hm⟩ =>
    let ⟨c, hc, ht⟩ := AuxStruct315.down (fun n => ofDual (a n)) (fun _ _ h => ha h)
      ⟨-m, by rintro _ ⟨n, rfl⟩; exact neg_le.1 (hm ⟨n, rfl⟩)⟩
    ⟨toDual c, hc, ht.neg⟩
  down a ha := fun ⟨m, hm⟩ =>
    let ⟨c, hc, ht⟩ := AuxStruct315.up (fun n => ofDual (a n)) (fun _ _ h => ha h)
      ⟨-m, by rintro _ ⟨n, rfl⟩; exact le_neg.1 (hm ⟨n, rfl⟩)⟩
    ⟨toDual c, hc, ht.neg⟩

section Lattice
variable {L L' : Type*} [Lattice L] [AuxStruct315 L] [Lattice L'] [AuxStruct315 L'] {P : L → L' → Prop}

theorem aux_le_lem_10318 (iso : ∀ {a a' b b'}, P a a' → P b b' → aux_decl_247 a' b' = aux_decl_247 a b)
    (dense : ∀ a, a ∈ aux_decl_224 {b | ∃ b', P b b'}) (a : L) :
    ∃ c : L', ∀ x x', P x x' → aux_decl_247 c x' ≤ aux_decl_247 a x := by
  choose b hb hd using fun n : ℕ => dense a (1 / ((n : ℝ) + 1)) (by positivity)
  choose b' hP using hb
  have hda : Tendsto (fun n => aux_decl_247 a (b n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => AuxStruct315.aux_le_lem_7355 _ _) (fun n => (hd n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨c, hc⟩ := AuxStruct315.aux_lem_21994 b' fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (hda.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨k, fun m hm n hn => ?_⟩
    rw [iso (hP m) (hP n)]
    linarith [AuxStruct315.aux_le_lem_7107 (b m) a (b n), AuxStruct315.aux_eq_lem_10867 (b m) a, hk m hm, hk n hn]
  refine ⟨c, fun x x' hx => ge_of_tendsto' (f := fun n => aux_decl_247 (b' n) c + aux_decl_247 a (b n) + aux_decl_247 a x)
    (by simpa using (hc.add hda).add_const (aux_decl_247 a x)) fun n => ?_⟩
  linarith [AuxStruct315.aux_le_lem_7107 c (b' n) x', AuxStruct315.aux_le_lem_7107 (b n) a x, AuxStruct315.aux_eq_lem_10867 c (b' n),
    AuxStruct315.aux_eq_lem_10867 (b n) a, iso (hP n) hx]

theorem aux_eq_lem_8432 (val_eq : ∀ {a a'}, P a a' → val a' = val a)
    (sup : ∀ {a a' b b'}, P a a' → P b b' → P (a ⊔ b) (a' ⊔ b'))
    (dense : ∀ a, a ∈ aux_decl_224 {b | ∃ b', P b b'}) :
    ∃ f : LatticeHom L L', (∀ a a', P a a' → f a = a') ∧ ∀ a, val (f a) = val a := by
  let _ := auxDef_12435 L
  let _ := auxDef_12435 L'
  obtain ⟨f, hfP, hfv, h_step_53241⟩ := AuxStruct315.aux_lem_131 (L := Lᵒᵈ) (L' := L'ᵒᵈ)
    (P := fun a a' => P (ofDual a) (ofDual a')) (fun h => congrArg Neg.neg (val_eq h))
    sup fun a ε hε => by
      obtain ⟨b, ⟨b', hb⟩, h⟩ := dense (ofDual a) ε hε
      exact ⟨toDual b, ⟨toDual b', hb⟩, (neg_sub_neg _ _).trans_lt h⟩
  let g : SupHom L L' := ⟨fun a => ofDual (f (toDual a)), fun a b => h_step_53241 (toDual a) (toDual b)⟩
  have aux_sym_6589 : ∀ a, val (g a) = val a := fun a => neg_inj.1 (hfv (toDual a))
  refine ⟨⟨g, fun a b => AuxStruct315.aux_eq_lem_1841
    (le_inf (OrderHomClass.mono g inf_le_left) (OrderHomClass.mono g inf_le_right)) ?_⟩,
    fun a a' h => congrArg ofDual (hfP _ _ h), aux_sym_6589⟩
  show val (g a ⊓ g b) ≤ val (g (a ⊓ b))
  linarith [AuxStruct315.aux_sym_4634 (g a) (g b), AuxStruct315.aux_sym_4634 a b, aux_sym_6589 a, aux_sym_6589 b, aux_sym_6589 (a ⊔ b), aux_sym_6589 (a ⊓ b),
    congrArg (val (L := L')) (SupHomClass.map_sup g a b)]
end Lattice

variable {R : Type} [CommRing R] {N N' : aux_sym_3844.{u} R}

theorem aux_lem_4361 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : N.Sub κ) :
    aux_sym_6360 (B.aux_sym_254 t : N.Sub ι) =
      aux_sym_6360 (⊤ : N.Sub ι) + aux_sym_6360 B - aux_sym_6360 ((⊤ : N.Sub ι).map t ⊔ B : N.Sub κ) := by
  have h1 := aux_sym_3844.eq_of_matrix_lem_354 t (B.aux_sym_254 t : N.Sub ι)
  have h2 := aux_sym_3844.eq_of_matrix_lem_354 t (⊤ : N.Sub ι)
  rw [AuxStruct26.Sub.aux_eq_lem_36, inf_of_le_right (AuxStruct26.Sub.aux_lem_427 t bot_le)] at h1
  rw [top_inf_eq] at h2
  linarith [aux_sym_3844.aux_eq_lem_14465 ((⊤ : N.Sub ι).map t) B]

theorem eq_of_matrix_lem_576 {P : ∀ (ι : Type) [Fintype ι], N.Sub ι → N'.Sub ι → Prop}
    (aux_sym_9251 : ∀ {ι} [Fintype ι] {A A'}, P ι A A' → aux_sym_6360 A' = aux_sym_6360 A) (top : ∀ ι [Fintype ι], P ι ⊤ ⊤)
    (sup : ∀ {ι} [Fintype ι] {A A' B B'}, P ι A A' → P ι B B' → P ι (A ⊔ B) (A' ⊔ B'))
    (map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A A'},
      P ι A A' → P κ (A.map t) (A'.map t))
    (dense : ∀ ι [Fintype ι] (A : N.Sub ι), A ∈ aux_decl_224 {B | ∃ B', P ι B B'}) :
    ∃ χ : N.toAuxStruct26.Hom N'.toAuxStruct26, AuxNs2400 χ ∧ ∀ ι [Fintype ι] A A', P ι A A' → χ.app ι A = A' := by
  have key : ∀ (ι : Type) [Fintype ι], ∃ f : BoundedLatticeHom (N.Sub ι) (N'.Sub ι),
      (∀ A A', P ι A A' → f A = A') ∧ ∀ A, val (f A) = val A := fun ι _ =>
    let ⟨f, hP, aux_sym_6589⟩ := aux_eq_lem_8432 (P := P ι) (fun h => by simpa [aux_eq_lem_4150] using aux_sym_9251 h)
      sup (dense ι)
    ⟨⟨f, hP _ _ (top ι), aux_sym_7861.aux_eq_lem_16269 ((aux_sym_6589 ⊥).trans ((aux_eq_lem_4150 _).trans aux_sym_3844.aux_eq_zero_lem_1398)).le⟩,
      hP, aux_sym_6589⟩
  choose F hP aux_sym_6589 using key
  have hlg : ∀ (ι : Type) [Fintype ι] A, aux_sym_6360 (F ι A) = aux_sym_6360 A := fun ι _ A => by
    simpa [aux_eq_lem_4150] using aux_sym_6589 ι A
  have aux_sym_5060 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : N.Sub ι),
      F κ (A.map t) = (F ι A).map t := fun t => AuxStruct315.aux_eq_lem_7791 (dense _)
    (fun A B => (AuxStruct315.aux_le_lem_4863 (OrderHomClass.mono _) (aux_sym_6589 _) _ _).trans (aux_sym_3844.le_of_matrix_lem_186 t A B))
    (fun A B => (aux_sym_3844.le_of_matrix_lem_186 t _ _).trans (AuxStruct315.aux_le_lem_4863 (OrderHomClass.mono _) (aux_sym_6589 _) A B))
    fun A ⟨A', h⟩ => by rw [hP _ A A' h, hP _ _ _ (map t h)]
  have hcomap : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : N.Sub κ),
      F ι (B.aux_sym_254 t) = (F κ B).aux_sym_254 t := fun t B => by
    refine aux_sym_3844.aux_eq_lem_8229 ((AuxStruct26.Sub.le_of_matrix_lem_7 t _).trans ?_) (le_of_eq ?_)
    · rw [← aux_sym_5060]; exact AuxStruct26.Sub.aux_lem_427 t (OrderHomClass.mono _ (AuxStruct26.Sub.le_of_matrix_lem_3 t B))
    · rw [hlg, aux_lem_4361, aux_lem_4361, ← hlg _ B, ← hlg _ ⊤, ← hlg _ (_ ⊔ B), SupHomClass.map_sup, aux_sym_5060,
      TopHomClass.map_top]
  exact ⟨⟨F, aux_sym_5060, hcomap⟩, hlg, hP⟩

end aux_sym_4249.AuxNs6263
