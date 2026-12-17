import Proofs.WittVector.WittMvpolyMatrix74
section

noncomputable section
namespace aux_sym_4781.AuxNs4098
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

section
variable (p : ℕ) [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]

def auxDef_9475 (g : auxDef_1885 N q (aux_decl_916 N t)) (k : Fin N) (b : Fin (N - 1)) : auxDef_11688 N q d (aux_decl_916 N t) :=
  .inr (.inr (.inr (.inl (g, k, b))))

def wittDef_28 (M : ℤ) : WittVector p (aux_sym_1256.aux_sym_7932 p) := Ring.inverse ((M : WittVector p
    (aux_sym_1256.aux_sym_7932 p)) ^ aux_decl_916 N t)

def wittRingHomSumDef_6 (M : ℤ) (i : Fin d) (g : auxDef_1885 N q (aux_decl_916 N t)) (a : Fin (N - 1) → WittVector p
    (aux_sym_1256.aux_sym_7932 p)) :
    aux_sym_3628 p (Fin (N + 1)) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t +
        1) :=
  Fin.cases (motive := fun _ => WittVector p (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs4022 N q d (aux_decl_916 N t) ×
      Fin d => aux_sym_10064 N q t + 1))
    (aux_sym_3790 p _ (aux_sym_1256.aux_sym_7932 p) (AuxNs4022.u g, i)) fun k =>
    ∑ b, WittVector.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs4022 N q d (aux_decl_916 N t) ×
        Fin d => aux_sym_10064 N q t + 1)
      (wittDef_28 p N t M * a b) * aux_sym_3790 p _ (aux_sym_1256.aux_sym_7932 p) (AuxNs4022.y' g k b, i)

def wittMatrixRingHomDef_2 (σ : Fin d → (R →+* WittVector p (aux_sym_1256.aux_sym_7932 p))) (B : Fin q → Matrix (Fin N) (Fin
    N) R) (M : ℤ)
    (i : Fin d) (g : auxDef_1885 N q (aux_decl_916 N t)) (a : Fin (N - 1) → WittVector p (aux_sym_1256.aux_sym_7932 p)) :
    aux_sym_3628 p (Fin N) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) :=
  aux_sym_3628.map (ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Fin (N + 1) => aux_sym_10064 N q t + 1) (wittRingHomSumDef_6 p N q d t M i g
      a)).toRingHom
    (aux_sym_3628.map (ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Fin N => aux_sym_10064 N q t + 1)
        (auxDef_7157 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_10064 N q t) N fun k => (g.2 k : ℕ))).toRingHom
      (wittMatrixRingHomDef_4 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_10064 N q t) N (auxDef_11288 p N q d σ B i g.1)))

def wittMatrixRingHomDef_13 (σ : Fin d → (R →+* WittVector p (aux_sym_1256.aux_sym_7932 p))) (B : Fin q → Matrix (Fin N) (Fin
    N) R) (M : ℤ)
    (i : Fin d) (g : auxDef_1885 N q (aux_decl_916 N t)) (a : Fin (N - 1) → WittVector p (aux_sym_1256.aux_sym_7932 p)) :
    aux_sym_3628 p (Fin N) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : auxDef_11688 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) :=
  fun j => ∑ k, WittVector.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : auxDef_11688 N q d
      (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1)
      (auxDef_11288 p N q d σ B i g.1 j k * wittDef_28 p N t M) *
    ∑ b, WittVector.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : auxDef_11688 N q d (aux_decl_916 N t)
        × Fin d => aux_sym_10064 N q t + 1)
      (a b) * aux_sym_3790 p _ (aux_sym_1256.aux_sym_7932 p) (auxDef_9475 N q d t g k b, i)

def wittMatrixRingHomDef_14 (σ : Fin d → (R →+* WittVector p (aux_sym_1256.aux_sym_7932 p))) (B : Fin q → Matrix (Fin N) (Fin
    N) R)
    (h_step_30785 : Fin d → Fin q) (M M₀ : ℤ) (aux_sym_4775 : ℕ) (j₁ j₂ : Fin N) (i : Fin d) (g : auxDef_1885 N q (aux_decl_916 N t))
    (a : Fin (N - 1) → WittVector p (aux_sym_1256.aux_sym_7932 p)) :
    aux_sym_3628 p (Fin N) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) :=
  aux_sym_3628.map (ev (aux_sym_1256.aux_sym_7932 p) (fun _ : auxDef_11688 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1)
      (wittMatrixRingHomDef_12 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_10064 N q t + 1))).toRingHom
    (wittMatrixRingHomDef_13 p N q d t σ B M i g a)
end

end aux_sym_4781.AuxNs4098
