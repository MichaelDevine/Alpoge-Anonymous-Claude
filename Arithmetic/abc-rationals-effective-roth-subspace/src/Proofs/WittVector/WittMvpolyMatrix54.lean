import Proofs.WittVector.WittMvpolyMatrix60

noncomputable section
namespace aux_sym_4781.AuxNs4098.AuxNs2724
open aux_sym_5167 aux_sym_5167.AuxNs191 aux_sym_5167.AuxNs191.AuxNs380
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167

section
variable (p : ℕ) [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]

def auxDef_4032 (g : Fin q) (k : Fin N) (b : Fin (N - 1)) : auxDef_4446 N q d :=
  .inr (.inr (.inr (.inl (g, k, b))))

def wittDef_29 (M : ℤ) : WittVector p (aux_sym_1256.aux_sym_7932 p) :=
  Ring.inverse ((M : WittVector p (aux_sym_1256.aux_sym_7932 p)) ^ aux_sym_4307 N q t)

def wittRingHomSumDef (M : ℤ) (i : Fin d) (g : Fin q) (a : Fin (N - 1) → WittVector p (aux_sym_1256.aux_sym_7932 p)) :
    aux_sym_3628 p (Fin N) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) := fun k =>
    ∑ b, WittVector.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs2444 N q d × Fin d =>
        aux_sym_4757 N q t + 1)
      (wittDef_29 p N q t M * a b) * aux_sym_3790 p _ (aux_sym_1256.aux_sym_7932 p) (AuxNs2444.y' g k b, i)

def wittMatrixRingHomDef_8 (σ : Fin d → (R →+* WittVector p (aux_sym_1256.aux_sym_7932 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ)
    (i : Fin d) (g : Fin q) (a : Fin (N - 1) → WittVector p (aux_sym_1256.aux_sym_7932 p)) :
    aux_sym_3628 p (Fin N) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) :=
  aux_sym_3628.map (ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Fin N => aux_sym_4757 N q t + 1) fun k =>
      aux_sym_3790 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (AuxNs2444.u g k, i) ^ aux_sym_4307 N q t *
        wittRingHomSumDef p N q d t M i g a k).toRingHom
    (wittMatrixRingHomDef_4 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_4757 N q t) N (wittMatrixRingHomDef_9 p N q d σ B i g))

def wittMatrixRingHomDef (σ : Fin d → (R →+* WittVector p (aux_sym_1256.aux_sym_7932 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ)
    (i : Fin d) (g : Fin q) (a : Fin (N - 1) → WittVector p (aux_sym_1256.aux_sym_7932 p)) :
    aux_sym_3628 p (Fin N) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : auxDef_4446 N q d × Fin d => aux_sym_4757 N q t + 1) :=
  fun j => ∑ k, WittVector.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ :
      auxDef_4446 N q d × Fin d => aux_sym_4757 N q t + 1)
      (wittMatrixRingHomDef_9 p N q d σ B i g j k * wittDef_29 p N q t M) *
    ∑ b, WittVector.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : auxDef_4446 N q d × Fin d =>
        aux_sym_4757 N q t + 1)
      (a b) * aux_sym_3790 p _ (aux_sym_1256.aux_sym_7932 p) (auxDef_4032 N q d g k b, i)

def wittMatrixRingHomDef_7 (σ : Fin d → (R →+* WittVector p (aux_sym_1256.aux_sym_7932 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R)
    (h_step_30785 : Fin d → Fin q) (M M₀ : ℤ) (aux_sym_4775 : ℕ) (j₁ j₂ : Fin N) (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (aux_sym_1256.aux_sym_7932 p)) :
    aux_sym_3628 p (Fin N) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) :=
  aux_sym_3628.map (ev (aux_sym_1256.aux_sym_7932 p) (fun _ : auxDef_4446 N q d × Fin d => aux_sym_4757 N q t + 1)
      (wittMatrixRingHomDef_11 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_4757 N q t + 1))).toRingHom
    (wittMatrixRingHomDef p N q d t σ B M i g a)
end

end aux_sym_4781.AuxNs4098.AuxNs2724
