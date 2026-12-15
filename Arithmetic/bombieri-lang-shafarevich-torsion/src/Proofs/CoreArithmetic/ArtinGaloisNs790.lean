import Proofs.ArtinGalois.ArtinGaloisNs790JacobianConvexMeasureCone

namespace ArtinGaloisNs790

open Height

def up {M : AlgClosureLoc10} (p : Fin 6 → M × M) : Fin 6 → AlgebraicNumbers × AlgebraicNumbers := fun i => ((p i).1, (p i).2)

end ArtinGaloisNs790
