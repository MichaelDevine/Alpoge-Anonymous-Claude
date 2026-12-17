module

public import Proofs.Matrix.MatrixEnnrealEqZero
public import Proofs.Topology.TendstoNhdsFilterLe6

@[expose] public section

open Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs6263
open AuxStruct315 AuxStruct26 aux_sym_3844
universe u

section Lattice
variable {L L' : Type*} [Lattice L] [AuxStruct315 L] [Lattice L'] [AuxStruct315 L'] {P : L → L' → Prop}

theorem aux_le_lem_10318 (iso : ∀ {a a' b b'}, P a a' → P b b' → aux_decl_247 a' b' = aux_decl_247 a b)
    (dense : ∀ a, a ∈ aux_decl_224 {b | ∃ b', P b b'}) (a : L) : ∃ c : L', ∀ x x', P x x' → aux_decl_247 c x' ≤ aux_decl_247 a x := by
  choose b hb aux_sym_3679 using fun n : ℕ => dense a (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  choose b' hb' using hb
  have lim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨c, hc⟩ := aux_lem_21994 b' fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (lim.eventually_lt_const (half_pos hε))
    refine ⟨k, fun m hm n hn => ?_⟩
    rw [iso (hb' m) (hb' n)]
    linarith [aux_le_lem_7107 (b m) a (b n), aux_eq_lem_10867 (b m) a, aux_sym_3679 m, aux_sym_3679 n, hk m hm, hk n hn]
  refine ⟨c, fun x x' hx => ?_⟩
  have lim' := (hc.add lim).add_const (aux_decl_247 a x)
  rw [add_zero, zero_add] at lim'
  refine ge_of_tendsto' lim' fun n => ?_
  linarith [iso (hb' n) hx, aux_le_lem_7107 c (b' n) x', aux_eq_lem_10867 c (b' n), aux_le_lem_7107 (b n) a x, aux_eq_lem_10867 (b n) a, aux_sym_3679 n]

theorem aux_eq_lem_8432 (val_eq : ∀ {a a'}, P a a' → val a' = val a)
    (sup : ∀ {a a' b b'}, P a a' → P b b' → P (a ⊔ b) (a' ⊔ b')) (dense : ∀ a, a ∈ aux_decl_224 {b | ∃ b', P b b'}) :
    ∃ f : LatticeHom L L', (∀ a a', P a a' → f a = a') ∧ ∀ a, val (f a) = val a := by
  have iso : ∀ {a a' b b'}, P a a' → P b b' → aux_decl_247 a' b' = aux_decl_247 a b := fun {a a' b b'} ha hb => by
    simp only [aux_decl_247]
    linarith [aux_sym_4634 a b, aux_sym_4634 a' b', val_eq ha, val_eq hb, val_eq (sup ha hb)]
  choose f hf using aux_le_lem_10318 iso dense
  have ext : ∀ a a', P a a' → f a = a' := fun a a' h =>
    aux_eq_lem_553 (le_antisymm ((hf a a a' h).trans_eq (aux_sym_5233 a)) (aux_le_lem_7355 _ _))
  have aux_sym_10973 : ∀ a b, aux_decl_247 (f a) (f b) ≤ aux_decl_247 a b := fun a b => le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨x, ⟨x', hx⟩, aux_sym_3679⟩ := dense b (ε / 2) (half_pos hε)
    linarith [aux_le_lem_7107 (f a) x' (f b), aux_eq_lem_10867 x' (f b), hf a x x' hx, hf b x x' hx, aux_le_lem_7107 a b x]
  have aux_sym_1515 : ∀ a, val (f a) = val a := fun a => by
    refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
    obtain ⟨x, ⟨x', hx⟩, aux_sym_3679⟩ := dense a (ε / 2) (half_pos hε)
    have h₁ := abs_le.1 (aux_le_lem_3476 (f a) x')
    have h₂ := abs_le.1 (aux_le_lem_3476 a x)
    rw [abs_le]
    constructor <;> linarith [hf a x x' hx, val_eq hx]
  have hsup : ∀ a b, f (a ⊔ b) = f a ⊔ f b := fun a b => by
    refine aux_eq_lem_7791 dense (f := fun a => f (a ⊔ b)) (g := fun a => f a ⊔ f b)
      (fun _ _ => (aux_sym_10973 _ _).trans (aux_le_lem_9554 ..)) (fun _ _ => (aux_le_lem_9554 ..).trans (aux_sym_10973 _ _)) ?_ a
    rintro a ⟨a', ha⟩
    simp only [sup_comm a, sup_comm (f a)]
    refine aux_eq_lem_7791 dense (f := fun b => f (b ⊔ a)) (g := fun b => f b ⊔ f a)
      (fun _ _ => (aux_sym_10973 _ _).trans (aux_le_lem_9554 ..)) (fun _ _ => (aux_le_lem_9554 ..).trans (aux_sym_10973 _ _)) ?_ b
    rintro b ⟨b', hb⟩
    rw [ext _ _ (sup hb ha), ext _ _ ha, ext _ _ hb]
  have mono : Monotone f := OrderHomClass.mono (⟨f, hsup⟩ : SupHom L L')
  refine ⟨⟨⟨f, hsup⟩, fun a b => aux_eq_lem_1841 (mono.map_inf_le a b) ?_⟩, ext, aux_sym_1515⟩
  have h := aux_sym_4634 (f a) (f b)
  rw [← hsup, aux_sym_1515, aux_sym_1515, aux_sym_1515] at h
  change val (f a ⊓ f b) ≤ val (f (a ⊓ b))
  linarith [aux_sym_1515 (a ⊓ b), aux_sym_4634 a b]
end Lattice

variable {R : Type} [CommRing R] {N N' : aux_sym_3844.{u} R}

theorem aux_lem_4361 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : N.Sub κ) :
    aux_sym_6360 (B.aux_sym_254 t : N.Sub ι) = aux_sym_6360 (⊤ : N.Sub ι) + aux_sym_6360 B - aux_sym_6360 ((⊤ : N.Sub ι).map t ⊔ B : N.Sub κ) := by
  have e := congrArg ENNReal.toReal (N.rel_map t ⊤ B)
  rw [aux_eq_lem_7888 le_sup_right, aux_eq_lem_7888 le_top] at e
  linarith

theorem eq_of_matrix_lem_576 {P : ∀ (ι : Type) [Fintype ι], N.Sub ι → N'.Sub ι → Prop}
    (aux_sym_9251 : ∀ {ι} [Fintype ι] {A A'}, P ι A A' → aux_sym_6360 A' = aux_sym_6360 A) (top : ∀ ι [Fintype ι], P ι ⊤ ⊤)
    (sup : ∀ {ι} [Fintype ι] {A A' B B'}, P ι A A' → P ι B B' → P ι (A ⊔ B) (A' ⊔ B'))
    (map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A A'}, P ι A A' → P κ (A.map t) (A'.map t))
    (dense : ∀ ι [Fintype ι] (A : N.Sub ι), A ∈ aux_decl_224 {B | ∃ B', P ι B B'}) :
    ∃ χ : N.toAuxStruct26.Hom N'.toAuxStruct26, AuxNs2400 χ ∧ ∀ ι [Fintype ι] A A', P ι A A' → χ.app ι A = A' := by
  choose f ext hlg using fun (ι : Type) [Fintype ι] =>
    aux_eq_lem_8432 (L := N.Sub ι) (L' := N'.Sub ι) (P := P ι) aux_sym_9251 sup (dense ι)
  replace hlg : ∀ ι [Fintype ι] (A : N.Sub ι), aux_sym_6360 (f ι A) = aux_sym_6360 A := hlg
  have aux_sym_10973 : ∀ ι [Fintype ι] (A B : N.Sub ι), aux_decl_247 (f ι A) (f ι B) ≤ aux_decl_247 A B := fun ι _ =>
    aux_le_lem_4863 (OrderHomClass.mono (f ι)) (hlg ι)
  have aux_sym_5060 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : N.Sub ι),
      f κ (A.map t) = (f ι A).map t := fun {ι κ} _ _ t => by
    refine aux_eq_lem_7791 (L := N.Sub ι) (L' := N'.Sub κ) (dense ι) (fun A B => ?_) (fun A B => ?_) ?_
    · exact (aux_sym_10973 κ (A.map t) (B.map t)).trans (le_of_matrix_lem_186 t A B)
    · exact (le_of_matrix_lem_186 t (f ι A) (f ι B)).trans (aux_sym_10973 ι A B)
    · rintro A ⟨A', h⟩
      rw [ext κ _ _ (map t h), ext ι _ _ h]
  have htop : ∀ ι [Fintype ι], f ι ⊤ = ⊤ := fun ι _ => ext ι _ _ (top ι)
  have hbot : ∀ ι [Fintype ι], f ι ⊥ = ⊥ := fun ι _ => aux_sym_7861.aux_eq_lem_16269 ((hlg ι ⊥).trans aux_eq_zero_lem_1398).le
  have hcomap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : N.Sub κ),
      f ι (B.aux_sym_254 t) = (f κ B).aux_sym_254 t := fun {ι κ} _ _ t B => by
    refine aux_eq_lem_8229 (Sub.iff_of_matrix_lem_7.1 ?_) (le_of_eq ?_)
    · rw [← aux_sym_5060]
      exact OrderHomClass.mono (f κ) (Sub.le_of_matrix_lem_3 t B)
    · have e : f κ ((⊤ : N.Sub ι).map t ⊔ B) = (⊤ : N'.Sub ι).map t ⊔ f κ B := by
        rw [← htop, ← aux_sym_5060]
        exact SupHomClass.map_sup (f κ) _ B
      rw [aux_lem_4361, ← e, ← htop, hlg, hlg, hlg, hlg, aux_lem_4361]
  exact ⟨⟨fun ι _ => ⟨f ι, htop ι, hbot ι⟩, aux_sym_5060, hcomap⟩, hlg, ext⟩

end aux_sym_4249.AuxNs6263
