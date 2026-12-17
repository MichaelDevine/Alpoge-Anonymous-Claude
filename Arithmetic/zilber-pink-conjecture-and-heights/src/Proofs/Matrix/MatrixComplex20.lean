import Proofs.Polynomial.PolyMatrixFinrankEq3
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.Matrix.MatrixDetLinIndep8
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.aux_sym_6270
open Matrix Complex aux_sym_6671.L aux_sym_6671.aux_sym_10278 aux_sym_6671.aux_sym_10278.A
open W (aux_sym_11009 auxDef_194 aux_sym_4831 aux_sym_1372 aux_sym_816)
open aux_sym_10665 (aux_sym_4497 aux_decl_156 auxDef_10560 aux_sym_364)
open aux_sym_10665.P (aux_sym_4150)
open Z.aux_sym_4567 (aux_lem_27576)
variable {H D : AuxStruct54} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {z : aux_sym_3583 D.n ℝ} {q : ℚ} {l : aux_sym_5046 D.n ℚ} {γ : aux_sym_5527 D.n} {γ' : aux_sym_5527 H.n}
theorem aux_lem_7937 (cn : auxDef_10560) (k : aux_sym_8323) (aux_sym_9570 : auxDef_4023) : AuxNs4294 := fun n q => by
  refine ⟨q.den * n.factorial, max 1 q.num.natAbs * n.factorial, by positivity, by positivity, fun D H l φ z aux_sym_9054 _ i aux_sym_5243 s t => ?_⟩
  have h := aux_lem_28567 s t
  have q0 := Rat.num_pos.2 (aux_sym_3213 s t)
  have aux_sym_1303 : (q.den : ℝ) * q = (max 1 q.num.natAbs : ℕ) := by
    rw [max_eq_right (Int.natAbs_pos.2 q0.ne'), Nat.cast_natAbs, abs_of_pos q0]
    exact_mod_cast q.den_mul_eq_num
  obtain ⟨u, u1, aux_sym_8753, aux_sym_10939⟩ := aux_decl_517 h cn k
  refine ⟨fun f => ⟨up k s i aux_sym_5243, fun ⟨F, a, b⟩ => (h.aux_sym_5811 k a).imp fun G c => ⟨c.1, fun y m => (b y m).trans (c.2 y m)⟩⟩,
    u ^ (q.den * n.factorial), pow_mem (S := aux_sym_10665.P.aux_sym_10006 H) u1 _, aux_sym_10665.P.aux_sym_9876 (pow_mem (S := aux_sym_10665.P.aux_sym_10006 H) aux_sym_8753 _)
      fun y _ => (inv_pow _ _).symm, fun y m => ⟨?_, fun γ g γ' e f => ?_⟩⟩
  · rw [pow_mul (aux_decl_156 H y), ← h.aux_sym_8370.aux_decl_156 cn rfl aux_sym_1303 m, ← pow_mul, Pi.pow_apply, norm_pow, pow_right_comm, ← mul_pow, (aux_sym_10939 y m).2.1]
    rfl
  have a := aux_lem_27576 (((aux_lem_8125 D 3).1 γ).1 g).1
  have b := aux_sym_1011 s g e f m
  have c := (aux_sym_10939 y m).2.2 _ (aux_sym_47 γ' y) (Z.aux_sym_4567.aux_lem_24750 a.1) (aux_decl_833 b.1 y ▸ Z.aux_sym_4567.aux_lem_4067 a (h.mem y m))
  have d := aux_sym_6144 (D := aux_sym_10665.P.aux_sym_8370 (h.mem _ aux_sym_4150)) h.aux_sym_8370 cn rfl aux_sym_1303 (aux_mem_lem_771 _ g)
    (aux_decl_44 aux_sym_9570 s.hom.1 s.hom.2.1 (fun x => (s.hom.2.2 x).1) g e fun y m => (aux_sym_1011 s g e f m).2) b.1 aux_sym_9054 m
  rw [aux_eq_lem_10805, aux_eq_lem_10805, Pi.pow_apply, Pi.pow_apply, ← mul_pow]
  exact (congrArg (· ^ _) c).trans ((mul_pow _ _ _).trans (congrArg (· * _) d))
end aux_sym_6671.aux_sym_6529.aux_sym_6270
