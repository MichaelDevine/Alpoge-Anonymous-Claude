import Proofs.NumberField.NumberFieldMatrixFinrank24
import Proofs.Matrix.MatrixSubmoduleAlgHomExists

set_option autoImplicit false
noncomputable section
namespace aux_sym_9716.P.AuxNs223
open Matrix AuxNs4304 SchemeGaloisNs

variable {K : AuxStruct297} {A : AuxNs4256 K} {e : aux_sym_4014 →+* ℂ} {g : ℕ} (F : AuxNs4899 A e g)

theorem aux_decl_23 (N : ℕ+) (m m' : AuxNs257 g → ℤ) : F.torsion (fun i => m i / N) = F.torsion (fun i => m' i / N) ↔
    (fun i => (m i : ZMod N)) = fun i => (m' i : ZMod N) := by
  have := F.fld_491 1 N m m'
  rwa [one_smul, map_one, Matrix.map_one _ rfl rfl, one_mulVec] at this

def aux_sym_358 (N : ℕ+) : (AuxNs257 g → ZMod N) →+ SchemeGaloisNs.AuxStruct92 A := .mk' (fun p => F.torsion fun i => ((p i).cast : ℤ) / N) fun a b =>
  ((aux_decl_23 F N _ fun i => (a i).cast + (b i).cast).2 (funext fun i => by simp)).trans
    ((congrArg F.torsion (funext fun i => by rw [Int.cast_add, add_div]; rfl)).trans (F.torsion.map_add _ _))

theorem aux_eq_lem_12451 (N : ℕ+) (m : AuxNs257 g → ℤ) : aux_sym_358 F N (fun i => m i) = F.torsion fun i => m i / N :=
  (aux_decl_23 F N _ m).2 (funext fun i => by simp)

theorem aux_injective_lem_190 (N : ℕ+) : Function.Injective (aux_sym_358 F N) := fun a b h => by simpa using (aux_decl_23 F N _ _).1 h

theorem eq_of_zmod_lem_107 (s : SchemeGaloisNs.AuxNs181 K) (N : ℕ+) (p : AuxNs257 g → ZMod N) : s • aux_sym_358 F N p = aux_sym_358 F N ((F.law s).map (· N) *ᵥ p) :=
  (F.fld_491 s N _ _).2 (by simp)

theorem aux_eq_lem_2240 (N : ℕ+) (R : SchemeGaloisNs.AuxStruct92 A) (o : (N : ℕ) • R = 0) : ∃ p, aux_sym_358 F N p = R := by
  have inj : Function.Injective (aux_sym_3628.map A (i := algebraMap K aux_sym_4014) e rfl) := AuxNs372.injective_of_ring_hom_lem_3 (aux_sym_4240.aux_sym_7528.aux_sym_3836 A) e rfl
  obtain ⟨z, hz⟩ := F.exp_fld_19.surj (aux_sym_3628.map A e rfl R)
  obtain ⟨m, q⟩ := (F.kernel ((N : ℕ) • z)).1 (by rw [map_nsmul, hz, ← map_nsmul, o, map_zero])
  refine ⟨fun i => m i, inj ?_⟩
  rw [aux_eq_lem_12451, F.map_torsion, ← hz]
  refine congrArg F.exp (nsmul_right_injective N.ne_zero ?_)
  beta_reduce
  rw [q, ← mulVec_smul]
  exact congrArg _ (funext fun i => by simp [mul_div_cancel₀])

theorem aux_sym_6375 (s : SchemeGaloisNs.AuxNs181 K) (i j : AuxNs257 g) : F.law s i j ∈ aux_sym_6885 := by
  simp only [aux_sym_6885, Subring.mem_iInf]
  rintro N N' ⟨c, h⟩
  have c0 : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (h ▸ N'.ne_zero))
  have d : ∀ m : AuxNs257 g → ℤ, F.torsion (fun i => m i / N) = c • F.torsion fun i => m i / N' := fun m => by
    rw [← map_nsmul]
    exact congrArg _ (funext fun i => by rw [Pi.smul_apply, nsmul_eq_mul, h, Nat.cast_mul]; field_simp)
  have u : ∀ n : ℕ+, (fun i => ((Pi.single j 1 : AuxNs257 g → ℤ) i : ZMod n)) = Pi.single j 1 := fun n => funext fun i => by
    simp [Pi.single_apply]
  have a := (F.fld_491 s N' (Pi.single j 1) fun i => (F.law s i j N').cast).2 (by rw [u, mulVec_single_one]; exact funext fun i => by simp)
  have b := (F.fld_491 s N (Pi.single j 1) fun i => (F.law s i j N').cast).1 (by rw [d, d, smul_comm, a])
  rw [u, mulVec_single_one] at b
  exact ((congrFun b i).trans (ZMod.intCast_cast _)).symm

end aux_sym_9716.P.AuxNs223

open aux_sym_9716.P.AuxNs223 CategoryTheory MonObj Multiplicative in
theorem aux_sym_9716.P.aux_sym_7649 (_ : aux_sym_9716.aux_sym_655) : aux_sym_9716.auxDef_12162 := by
  intro K _ A _ e
  obtain ⟨F⟩ := ((AuxNs4304.aux_lem_23764 K).2 (aux_sym_7835 A) e).1
  let h : Multiplicative (SchemeGaloisNs.AuxStruct92 (aux_sym_7835 A)) →* AuxStruct92 A := .mk' (fun P => P.toAdd.hom) fun _ _ => rfl
  have hi : Function.Injective h := fun _ _ p => p
  let r : AuxNs181 K → Matrix (aux_sym_9078.aux_sym_6975 A.aux_decl_432) (aux_sym_9078.aux_sym_6975 A.aux_decl_432) aux_sym_6885 := fun s => .of fun i j => ⟨F.law (aux_sym_7594 s) i j, aux_sym_6375 F _ i j⟩
  have aux_sym_4077 := Matrix.map_injective (m := aux_sym_9078.aux_sym_6975 A.aux_decl_432) (n := aux_sym_9078.aux_sym_6975 A.aux_decl_432) (f := aux_sym_6885.subtype) Subtype.val_injective
  refine ⟨⟨⟨F.complex, ⟨⟨r, aux_sym_4077 (F.law.map_one.trans (Matrix.map_one _ rfl rfl).symm)⟩, fun s t =>
    aux_sym_4077 ((F.law.map_mul (aux_sym_7594 s) (aux_sym_7594 t)).trans (Matrix.map_mul (f := aux_sym_6885.subtype) (L := r s) (M := r t)).symm)⟩⟩,
    fun n => h.comp (AddMonoidHom.toMultiplicative (aux_sym_358 F n)), fun n => ⟨hi.comp (aux_injective_lem_190 F n), fun P => ⟨?_, fun o => ?_⟩⟩,
    fun s n p => .trans (Over.OverMorphism.ext rfl) (congrArg SchemeGaloisNs.aux_sym_3628.hom (eq_of_zmod_lem_107 F (aux_sym_7594 s) n p))⟩,
    F, rfl, fun _ => rfl, fun n m => congrArg SchemeGaloisNs.aux_sym_3628.hom (aux_eq_lem_12451 F n m)⟩
  · rintro ⟨p, rfl⟩
    rw [← map_pow, show p ^ (n : ℕ) = 1 from funext fun i => show (n : ℕ) • p.toAdd i = 0 by simp, map_one]
  · obtain ⟨p, q⟩ := aux_eq_lem_2240 F n (Additive.ofMul P) (hi ((h.map_pow (ofAdd (Additive.ofMul P)) n).trans (o.trans h.map_one.symm)))
    exact ⟨ofAdd p, congrArg SchemeGaloisNs.aux_sym_3628.hom q⟩
