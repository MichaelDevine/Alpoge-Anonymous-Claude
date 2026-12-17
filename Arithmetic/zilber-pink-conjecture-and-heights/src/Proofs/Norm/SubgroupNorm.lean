import Proofs.Complex.ComplexMod21
import Proofs.MvPolynomial.MvpolySubmoduleSubgroup3

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs165.aux_sym_7528
open Set aux_sym_6671.AuxStruct23

theorem aux_sym_138 : auxDef_3149 := fun v cone aux_sym_10790 aux_sym_9575 ⟨S⟩ D Γ M M0 l le => by
  classical
  have m : ∀ N, N ∣ 3 * M → D.aux_sym_5807 (3 * M) ≤ D.aux_sym_5807 N := fun N d γ g => ((v.lv D N).1 γ).2 ⟨aux_decl_416 v.lv g, fun i j =>
    (Int.natCast_dvd_natCast.2 d).trans ((((v.lv D _).1 γ).1 g).2 i j)⟩
  have p : 0 < 3 * M := Nat.mul_pos three_pos M0
  have f : ∀ H ≤ D.aux_sym_5807 1, ((D.aux_sym_5807 (3 * M)).subgroupOf H).FiniteIndex := fun H h => ⟨fun z => ((v.aux_sym_9982 D).1 _ p).2.1
    (Subgroup.relIndex_eq_zero_of_le_right h z)⟩
  obtain ⟨w, u, G⟩ := aux_decl_173 v.lv v.ho v.nu cone aux_sym_10790 ((S.C D).base 3 three_pos dvd_rfl).1 ((S.C D).base _ p (dvd_mul_right 3 M)).1
    ⟨m 3 (dvd_mul_right 3 M), f _ fun _ g => aux_mem_lem_1826 v.lv (aux_decl_416 v.lv g)⟩ ((m M (dvd_mul_left M 3)).trans l)
    fun y h => ⟨aux_sym_7193 v.a2 v.aux_sym_1033 aux_sym_9575 _ three_pos dvd_rfl h, aux_sym_7193 v.a2 v.aux_sym_1033 aux_sym_9575 _ p (dvd_mul_right 3 M) h⟩
  have := f Γ le
  obtain ⟨N, t, T⟩ := G.norm v.lv v.ho v.nu le fun γ g y => aux_lem_24160 v.lv v.aux_sym_10256 v.aux_sym_6849 v.aux_sym_1033 (le g)
  obtain ⟨r, t, T⟩ := T.fin
  exact ⟨r, _, t, ⟨fun i => ⟨aux_mem_lem_2278 v.nu (T.aux_sym_4243 i).1 (T.aux_sym_4243 i).2.2, (T.aux_sym_4243 i).2.1⟩, T.ne, T.sep⟩, fun i => (T.aux_sym_4243 i).2.2,
    fun y h => (T.alg y h).aux_decl_448⟩
end aux_sym_6671.AuxNs165.aux_sym_7528
